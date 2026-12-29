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

    def test_bad_stripe(self):
        start = storage.ENTRY.size * len(self.table["symbols"])
        first = start + 1 + 5 * (self.stripes[start] + 1)
        invalid = self.stripes[:first] + bytes([255]) + self.stripes[first+1:]
        for data in (self.stripes[:-1], self.stripes + bytes(1), invalid):
            with self.assertRaises(ValueError):
                storage.unpack_stripes(self.table, data)


if __name__ == "__main__":
    unittest.main()
