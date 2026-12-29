# Optional storage for the combined interaction net

[storage.py](storage.py) packs the [combined table](generated/combined_machine.json.gz)
and checks that expansion preserves every rule, including the order of its
agents and wires. It also builds a binary lookup index and checks every
ordered pair of symbols against the explicit rules. Run from the repository
root with Python 3.10 or later. This check writes no files.

```sh
python3 inet/storage.py
```

To save the products and index, expand the products and check the restored
table, use a temporary directory.

```sh
out=$(mktemp -d)
python3 inet/storage.py --pack "$out/products.json.gz" --index "$out/index.bin"
python3 inet/storage.py --source "$out/products.json.gz" --unpack "$out/table.json.gz"
python3 inet/verify.py "$out/table.json.gz"
```

| Quantity | Combined table |
| --- | ---: |
| Wiring templates | 1,455 |
| Product rules | 2,276 |
| Concrete rules after expansion | 9,921 |
| Packed JSON, gzip level 9 on Python 3.13 | 56,552 bytes |
| Binary lookup index | 9,852 bytes |
| Ordered symbol pairs checked | 603,729 |

The two formats are independent. The Rust runtime still reads the ordinary
table. The sizes above describe stored bytes and exclude any runtime costs.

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

## Lookup index

The 187 positive symbols are columns. Each negative symbol has a bitmap
whose set bits identify the columns with a rule. The 590 negative symbols
use just 281 distinct bitmaps. Two rows can share a bitmap even if all
their replacements differ.

For each of the 777 symbols, the directory stores two little-endian 16-bit
integers. A positive entry holds its column and zero. A negative entry
holds 187 plus its bitmap ID and the number of rules in preceding negative
rows. Columns and rows follow symbol ID order within each polarity.
The directory takes 3,108 bytes. The bitmaps follow in ID order, each
stored in 24 bytes with column zero at the low bit of the first byte.
They occupy 6,744 bytes.

A pair of equal polarity has no rule. Otherwise test the positive column
in the negative row's bitmap. An unset bit means the rule is absent.
For a set bit, count the set bits in lower-numbered columns and add
the row's offset. The result is a zero-based ordinal in the list of rules
sorted by negative input and then positive input. Reversing the inputs
gives the same result.
