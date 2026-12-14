# A raw midpoint can require twice the signed key’s height parameter

Let $Q(h)=2^{2^h}$. From an accepted row with signed key $e\le Q(h)$, even at scope depth zero, no fixed $C$ ensures that its transitivity midpoint fits $Q(h+C)$. This can happen when both external endpoints are the same redex. The transitivity constructor stores the two child keys. Its clauses read the midpoint as the right endpoint of the first child and the left endpoint of the second. [Signed row fields and premises](../../../../../theories/self_consistency/manuscript_step2/arithmetic_equations/EquationProgram.v)

Write $c$ for the term sort zero, and let $L(t)=\operatorname{app}(c,t)$. Under one binder take the body $b_m=L^m(\mathrm{var}_0)$, and in the empty context take the operand $u_m=L^m(c)$. The original cutoff-zero substitution yields $L^{2m}(c)$. Let $p_m$ be the one-step reduction of the redex $(\lambda x:c.\,b_m)\,u_m$, and let $e_m$ be transitivity of $p_m$ with its symmetry. The redex terms are scoped, as required by the original contraction clause. Both external endpoints of this equality are the redex, and its midpoint is the contractum. [Native endpoint functions](../../../../../theories/self_consistency/NativeProofCodes.v) · [Literal step and equality serialization](../../../../../theories/self_consistency/CertificateSerialization.v)

## All-index bound

The physical pairing is $P(x,y)=32+(x+y)^2+x$. Sort zero has code 52 and variable zero has code 62. On the spine, $L(x)=P(8,P(52,x))$. For $x\ge52$, $x^4\le L(x)\le125x^4$, since a pairing whose fields are at most $z\ge52$ is at most $5z^2$. Thus each of the two depth-$m$ input spines has base-two logarithm at most $9\cdot4^m$. Its initial logarithm is at most 6 and each addition of a spine node multiplies that logarithm by four and adds at most 7. [Pairing and tag numbers](../../../../../theories/self_consistency/ArithmeticTreeCodes.v) · [Original term constructors](../../../../../theories/self_consistency/ArithmeticCheckerProgram.v)

There are at most seven physical pairings on a path above either input spine in the equality key. Each doubles the current log bound and adds at most 3. Therefore
$$
  \log_2 e_m \le 128(9\cdot4^m+3) \le 2^{2m+11},\qquad
  e_m \le Q(2m+11).
$$
The two identical outer redex endpoints have four pairing layers above the spines and satisfy the same upper bound. Iterating the lower spine inequality $2m$ times gives $L^{2m}(52)\ge 52^{4^{2m}}\ge Q(4m)$. Setting $h=2m+11$ and taking $2m>11+C$ proves the claim. In the exact $m=4$ sample, the least $Q$-height for the signed key is 18, both outer endpoints fit at 15, and the midpoint first fits at 19. [Exact finite checks](midpoint-count.json) · [Bounded counting script](midpoint-count.py)

The same asymptotic separation is possible for a typed redex in an open context containing a type $A$, a function $f:A\to A$, and $x:A$. Use $f^m(x)$ for the operand and the lifted $f$ applied $m$ times to variable zero for the body. Under cutoff-zero substitution each lifted occurrence of $f$ returns to $f$. The left application fields still have constant physical size, so the input log-log height is $2m+O(1)$ and the midpoint’s is $4m+O(1)$.

This calculation concerns the raw field needed to inspect or install a child row. A chosen transitivity proof can still rebuild its own code directly from its two transformed child keys. A construction that stores the midpoint as an additional proof payload needs a separate price for it. Scope depth also needs a separate bound when an actual row address is required. `Recovery.copy` takes the sum of scope depth and physical key as a premise. The all-index separation above is a mathematical deduction from the encoding. The Python file computes five small instances. [Original receiver theorem](../../../../../theories/self_consistency/manuscript_step2/arithmetic_pass/preservation/cost/signed_substitution/physical/Recovery.v)
