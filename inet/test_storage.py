"""Lossless and malformed-input tests for the combined interaction-net table."""

import gzip
import json
import struct
import unittest

if __package__:
    from . import storage
else:
    import storage


class StorageTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plain = gzip.decompress(storage.SOURCE.read_bytes())
        cls.table = json.loads(cls.plain)
        cls.products = storage.pack(cls.table)
        cls.columns = storage.pack_columns(cls.products)
        cls.index = storage.make_index(cls.table)
        cls.stripes = storage.pack_stripes(cls.table, cls.index)

    def test_exact_expansion(self):
        for payload in (self.columns, storage.compress(self.products)):
            restored = storage.decode(payload)
            storage.check_table(restored)
            self.assertEqual(self.plain, gzip.decompress(storage.compress(restored)))

    def test_all_pairs(self):
        expanded = storage.unpack_stripes(self.table, self.stripes)
        self.assertEqual(expanded, self.index)
        storage.verify_index(self.table, expanded)

    def test_column_lengths(self):
        plain = gzip.decompress(self.columns)
        for data in (plain[:-1], plain + bytes(1)):
            with self.assertRaises(ValueError):
                storage.decode(gzip.compress(data))

    def test_endpoint_and_selector(self):
        header, data = gzip.decompress(self.columns).split(b"\n", 1)
        offset = 0
        # Both endpoints (column one) and output selectors (six) have invalid codes.
        for i in range(7):
            count, = struct.unpack_from("<I", data, offset)
            offset += 4
            if i in (1, 6):
                changed = data[:offset] + bytes([255]) + data[offset+1:]
                with self.assertRaises(ValueError):
                    storage.decode(gzip.compress(header + b"\n" + changed))
            offset += count

    def test_stripe_layout(self):
        # Find the cheapest split of every prefix under one-byte dictionary IDs.
        start = storage.ENTRY.size * len(self.table["symbols"])
        width = (sum(t["positive"] for t in self.table["symbols"]) + 7) // 8
        self.assertEqual(width, 24)
        masks = [bytes(self.index[i:i + width]) for i in range(start, len(self.index), width)]
        self.assertEqual(len(masks), 327)
        best = [(0, ())]
        for end in range(1, width + 1):
            choices = []
            for begin, (cost, widths) in enumerate(best):
                pieces = {mask[begin:end] for mask in masks}
                if len(pieces) <= 256:
                    length = end - begin
                    size = 1 + length * len(pieces) + len(masks)
                    choices.append((cost + size, widths + (length,)))
            best.append(min(choices))
        self.assertEqual(best[-1], (4409, (3, 3, 2, 2, 6, 4, 2, 2)))
        # The unversioned decoder fixes the stripe boundaries. Keep that
        # wire format and check both its actual size and the optimal bound.
        self.assertEqual(storage.WIDTHS, (3, 3, 2, 3, 7, 3, 3))
        self.assertEqual(len(self.stripes), 4994)
        self.assertEqual(len(self.stripes) - (256 + 2 * 161) - best[-1][0], 7)

    @staticmethod
    def small_table(columns):
        # Interleave the polarities and share a bitmap between rows 0 and 2.
        signs = [False, True, False, True, False] + [True] * (columns - 2)
        return dict(symbols=[dict(positive=s) for s in signs],
                    rules=[dict(pair=[1, 0]), dict(pair=[3, 2]), dict(pair=[1, 4])])

    def test_short_directory(self):
        table = self.small_table(191)
        index = storage.make_index(table)
        stripes = storage.pack_stripes(table, index)
        self.assertEqual(stripes[:3], bytes([0, 1, 0]))
        self.assertEqual(storage.unpack_stripes(table, stripes), index)
        # A reference to a different existing bitmap is valid syntax only.
        changed = bytes([0, 1, 1]) + stripes[3:]
        with self.assertRaisesRegex(ValueError, "supplied table"):
            storage.check_stripes(table, index, changed)

    def test_final_bitmap_bit(self):
        # The last stripe contains one dictionary entry and two references.
        # Its high bit is padding at 191 columns and a real column at 192.
        for columns, error in ((191, "padding"), (192, "supplied table")):
            table = self.small_table(columns)
            index = storage.make_index(table)
            stripes = bytearray(storage.pack_stripes(table, index))
            stripes[-3] |= 0x80
            with self.assertRaisesRegex(ValueError, error):
                storage.check_stripes(table, index, stripes)

    def test_bad_stripe(self):
        # The first 256 of 417 bitmap IDs occupy a byte, the rest two bytes.
        start = 256 + 2 * 161
        first = start + 1 + storage.WIDTHS[0] * (self.stripes[start] + 1)
        for data in (self.stripes[:start - 1], self.stripes[:start],
                     self.stripes[:-1], self.stripes + bytes(1)):
            with self.assertRaises(ValueError):
                storage.unpack_stripes(self.table, data)
        for offset, error in ((0, "bitmap IDs"), (257, "bitmap IDs"),
                              (first, "stripe ID")):
            invalid = bytearray(self.stripes)
            invalid[offset] = 255
            with self.assertRaisesRegex(ValueError, error):
                storage.unpack_stripes(self.table, invalid)

    def test_full_directory_compatibility(self):
        table = self.small_table(193)
        index = storage.make_index(table)
        start = storage.ENTRY.size * len(table["symbols"])
        legacy = index[:start] + storage.pack_masks(index[start:], struct.Struct("5s" * 5))
        storage.check_stripes(table, index, legacy)
        with self.assertRaises(ValueError):
            storage.check_stripes(table, index, legacy[:-1])

    def test_25_byte_stripes(self):
        table = self.small_table(193)
        index = storage.make_index(table)
        masks = index[storage.ENTRY.size * len(table["symbols"]):]
        striped = bytes([0, 1, 0]) + storage.pack_masks(masks, struct.Struct("3s3s2s3s6s4s2s2s"))
        self.assertEqual(storage.pack_stripes(table, index), striped)
        self.assertEqual(storage.unpack_stripes(table, striped), index)


if __name__ == "__main__":
    unittest.main()
