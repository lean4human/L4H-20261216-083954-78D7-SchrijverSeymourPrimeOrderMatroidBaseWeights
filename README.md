# Schrijver and Seymour’s prime-order bound for matroid base weights

## Original statement

Let $M$ be a finite matroid on $E$, let $p$ be prime, and let $w:E\to\mathbb Z_p$. If $S$ is the set of distinct base weight sums, then $|S|\ge \min\{p,\,1-r(M)+\sum_{g\in\mathbb Z_p} r(w^{-1}(g))\}$.

## Source or original work

The Garden credits the matroid generalization of Cauchy and Davenport to Alexander Schrijver and Paul D. Seymour. The proposition follows Theorem 2.1 of their original paper, including the correction of one minus the matroid rank.

## Definitions and assumptions

The matroid has finite ground set. The weight map assigns an arbitrary residue to each element. The rank of an empty weight fiber is zero.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Bases of many weights

https://web.archive.org/web/20241212173433id_/http://www.openproblemgarden.org/op/bases_of_many_weights

File SHA-256: dcf87deeb41b4d8ce2924f7e3ff445e88bfeba922bf7d7392b2c204097dbf1b2

Open Problem Garden, node 369, Discussion, cited Schrijver and Seymour Theorem 2.1

In a somewhat underappreciated paper of Schrijver and Seymour, they find a generalization of the Cauchy-Davenport theorem to matroids.  Namely, they prove the following.
Theorem (Schrijver, Seymour) Let $ M $ be a matroid on $ E $, let $ p $ be prime, and let $ w : E \rightarrow {\mathbb Z}_p $ be a map. Then $ \#\{ \sum_{b \in B} w(b) : B \mbox{ is a base} \} \ge \min \{p, \sum_{g \in {\mathbb Z}_p} rk(w^{-1}(g)) \} $.
