"""Small exact checks of the physical transitivity example. No proof table."""
import json

def pair(x, y):
    return 32 + (x+y)**2 + x

def app(f, arg):
    return pair(8, pair(f, arg))

def ceiling_height(x):
    # First h with x <= 2^(2^h), for x >= 2.
    return ((x-1).bit_length()-1).bit_length()

sort0 = pair(4, 0)
var0 = pair(5, 0)

def spine(m, leaf):
    for _ in range(m):
        leaf=app(sort0, leaf)
    return leaf

rows = []
for m in range(5):
    body, operand = spine(m, var0), spine(m, sort0)
    redex = app(pair(7, pair(sort0, body)), operand)
    step = pair(9, pair(sort0, pair(body, operand)))
    reduction = pair(17, step)
    equality = pair(19, pair(reduction, pair(18, reduction)))
    midpoint = spine(2*m, sort0)
    key_height, mid_height = ceiling_height(equality), ceiling_height(midpoint)
    assert key_height <= 2*m+11 and mid_height >= 4*m
    rows.append(dict(m=m,key_h=key_height,redex_h=ceiling_height(redex),midpoint_h=mid_height,
                     key_bits=equality.bit_length(),midpoint_bits=midpoint.bit_length()))
print(json.dumps(rows, indent=2))
