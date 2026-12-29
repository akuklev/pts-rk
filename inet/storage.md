# Optional storage for the combined interaction net

[storage.py](storage.py) groups the [combined checker's rules](generated/combined_machine.json.gz)
by wiring, then encodes the products in columns. A separate file indexes
the rules by the symbols that meet. Both files expand losslessly. These
formats are independent of the Rust executable and its embedded rule image.

Run from the repository root with Python 3.10 or later. These checks write
no tables. The tests compare the exact ordered JSON, enumerate all ordered
pairs including missing rules and exercise the decoders on damaged files.

```sh
python3 inet/storage.py
python3 -B inet/test_storage.py
```

To save the products and striped index, then recover the explicit table
and unstriped index, run these commands in order.

```sh
out=$(mktemp -d)
python3 inet/storage.py --columns "$out/products.bin.gz" --stripes "$out/stripes.bin"
python3 inet/storage.py --source "$out/products.bin.gz" --check-stripes "$out/stripes.bin" \
    --unpack "$out/table.json.gz" --index "$out/index.bin"
python3 inet/verify.py "$out/table.json.gz"
```

The `--source` option accepts an ordinary table, the JSON products written
by `--pack` or the column file written by `--columns`. The `--check-stripes`
option checks that the reconstructed directory and bitmaps match the
source table. Use distinct paths for the source, striped input and outputs.

| Quantity | Combined table |
| --- | ---: |
| Wiring templates | 1,812 |
| Product rules | 2,981 |
| Concrete rules after expansion | 9,998 |
| Column file, gzip level 9 on Python 3.13 | 47,014 bytes |
| Striped lookup file | 7,021 bytes |
| Ordered symbol pairs checked | 370,881 |

## Product rules

A template fixes the two input arities, the ordered output arities and every
wire. A product rule under that template lists two sets of input symbols X
and Y. It covers each pair in X × Y exactly once. Each output symbol is a
constant, a function of X alone or a function of Y alone. For instance, four
rules for two input symbols on each side can share a template when the first
output depends on the left input and the second on the right.

The encoder groups rows with the same set of partners. At each output
position the rows must either be individually constant or agree on the
entire sequence of values. The encoder tries both axes first and retains
the smaller cover. In `pts-rk-product-v1`, each entry in `patterns` is
`[wires, blocks]`. A block is `[X, Y, slots]`. A slot is a constant label
or an array beginning with 0 for X or 1 for Y, followed by one label per
symbol in that list.

## Product columns

The gzip stream starts with a single JSON line carrying the metadata and
format `pts-rk-product-columns-v1`. Ten binary columns follow, each with a
little-endian 32-bit element count.

| Columns in order | Contents |
| --- | --- |
| 1–3 | Wire counts by template, endpoints in wire order, block counts by template |
| 4–6 | Number of X symbols, Y symbols and output slots in each block |
| 7 | Slot selector, 0 for a constant, 1 for X, 2 for Y |
| 8–10 | X labels, Y labels and output labels |

The first seven columns hold bytes. A boundary slot uses its number from
0 to 23. Port k of output agent i uses 24 + 13i + k, starting with port
zero for its principal. The last three columns hold 16-bit labels, with
all low bytes preceding all high bytes within each column. A selector
determines whether to read one output label or one per member of X or Y.

## Lookup index

The 193 positive symbols are columns. Each negative symbol has a bitmap
whose set bits identify the columns with a rule. The 416 negative symbols
use just 300 distinct bitmaps. Two rows can share a bitmap even if all
their replacements differ.

For each of the 609 symbols, the directory stores two little-endian 16-bit
integers. A positive entry holds its column and zero. A negative entry
holds 193 plus its bitmap ID and the number of rules in preceding negative
rows. Columns and rows follow symbol ID order within each polarity.
The directory takes 2,436 bytes. In the expanded index the bitmaps follow
in ID order, each stored in 25 bytes with column zero at the low bit of
the first byte.

The striped file keeps the directory and divides each bitmap into five
pieces of five bytes. Each position gets a dictionary of distinct pieces.
The first dictionary has 154 entries, the second 198, the third 28, the
fourth 69 and the fifth 167. Each stripe stores a one-byte count minus one,
its dictionary and a one-byte reference for each of the 300 bitmaps.
Concatenating the five selected pieces recovers a complete bitmap.

A pair of equal polarity has no rule. Otherwise test the positive column
in the negative row's bitmap. An unset bit means the rule is absent.
For a set bit, count the set bits in lower-numbered columns and add
the row's offset. The result is a zero-based ordinal in the list of rules
sorted by negative input and then positive input. Reversing the inputs
gives the same result.
