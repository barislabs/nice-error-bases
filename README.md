# Nice error bases that are not of shift-and-multiply type

A *nice error basis* is a set of `d²` unitary `d × d` matrices, orthogonal for the trace inner product,
that is indexed by a finite group and multiplies like the group up to phases. Such bases are used in
quantum error correction. *Shift-and-multiply* bases are built from a Latin square and complex Hadamard
matrices. [Open Quantum Problem 6](https://oqp.iqoqi.oeaw.ac.at/nice-error-bases) asked whether every
nice error basis is equivalent to one of these.

**The answer is no.** This is a theorem of
[Andreas Klappenecker and Martin Rötteler](https://arxiv.org/abs/quant-ph/0301078) (2005). This
repository contains a complete Lean 4 proof.

## The statements

[Challenge.lean](Challenge.lean) contains the definitions and two theorems, without proofs:

- `exists_non_monomial_nice_error_basis`: some nice error basis cannot be turned into monomial matrices
  (one nonzero entry in each row and column) by any single unitary change of basis.
- `is_every_nice_error_basis_shift_and_multiply`: not every nice error basis is equivalent to a
  shift-and-multiply basis.

## The proof

1. **The basis.** For `p = 5` and `p = 11` the Weyl operators on `ℂ^p` have a symmetry of order three.
   Combining both with the Weyl operators on `ℂ³` gives a nice error basis in dimension
   `5 · 11 · 3 = 165`.
2. **Counting.** If it were monomial, at least 165 group elements would share an eigenvector. A
   counting argument shows that at most 99 can.
3. **The answer.** A nice error basis equivalent to a shift-and-multiply basis is monomial, so this one
   is not equivalent to any.

The dimension 165 is the paper's. The proof was worked out from the known result without reading the
paper's proof. A later comparison with arXiv version 1 found essentially the same construction and a
closely related argument: the paper shows that a certain group has no subgroup of index 165, while we
bound how many group elements share an eigenvector. We do not claim that the argument is new.

## Check it yourself

With Lean 4.36.0 and the Mathlib version pinned here:

```sh
lake exe cache get
lake build Challenge Solution
```

The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Credits

- The theorem is due to Andreas Klappenecker and Martin Rötteler, who were not involved here.
- The definitions, the statements and the lemmas on monomial matrices come from Google DeepMind's
  [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/OpenQuantumProblems/6.lean)
  (Apache-2.0), where the two theorems are stated without a proof. We rewrote the short proof of one
  helper lemma, `latinSquarePermMatrix_apply`, so that both files compile to the same term.
- Baris Ari directed the project. barislabs's AI agents, running on Claude Opus 5.6, wrote the rest of
  the Lean proofs and this text. Separate agents on the same model reviewed the proofs.

No human mathematician has reviewed the proofs. Details are in
[formalization.yaml](formalization.yaml). Licence: Apache-2.0.
