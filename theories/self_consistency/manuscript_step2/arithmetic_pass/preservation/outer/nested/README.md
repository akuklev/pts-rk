# A retained application inside a firing application

`ManuscriptOuterNested.Nested.from_site` applies the actual firing caller to a parent whose operand is the result of a retained application. The arguments are

```coq
Nested.from_site G e a t b u l g ef child op paid firing parent_op parent_price
  : derives G (AtApplication.result e (Nested.parent a b) (u 6) (u 7))
```

The retained site is `child : Site.input G e a t`. Its operator has a forward edge between the old and processed operator at erasures `l,g`, with signed key `ef` paid by the old operator certificate. The literal parent site supplies its flag-one link and the paid processed typing/label pair for its own operator.

| Parent operand field | Retained child field |
| --- | --- |
| Old key, subject, marks | `HitTyping.app_cert a`, `ap (a 7) (a 8)`, `ap (t 0) (t 1)` |
| Depth and contexts | `a 0`, `a 1`, `a 2` |
| Classifier and grade | `a 14`, `a 12` |
| Processed subject, marks and physical count | `t 6`, `t 7`, `t 10` |

The retained typing result supplies the key shared by its six and label rows. Its subject comparison supplies the forward signed key and both endpoint erasures. `Attach.run` opens the typing choice and writes these four selected values into the parent frame before invoking `ManuscriptConversionCaller.Caller.from_hit`. Both tickets charge the retained child’s original application key. The parent result charges its own original application key and retains its caller's result classifier and grade.

The [verification receipt](verification/receipt.json) records the focused build.
