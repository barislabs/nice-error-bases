/-
SPDX-License-Identifier: Apache-2.0

The definitions and the statements are copied from Google DeepMind's formal-conjectures,
FormalConjectures/OpenQuantumProblems/6.lean and
FormalConjecturesForMathlib/Combinatorics/LatinSquare.lean at commit 384a0d0e
(Copyright 2026 The Formal Conjectures Authors, Apache-2.0).
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Nice error bases that are not of shift-and-multiply type

A nice error basis is a basis of `d × d` unitary matrices, orthogonal for the trace inner product,
that is indexed by a group and multiplies like the group up to phases. Open Quantum Problem 6 asked
whether each is equivalent to a shift-and-multiply basis. Klappenecker and Rötteler showed that the
answer is no: some nice error basis cannot even be conjugated to monomial matrices.

* A. Klappenecker, M. Rötteler, On the monomiality of nice error bases, IEEE Trans. Inform. Theory 51
  (2005), 1084-1089, arXiv:quant-ph/0301078.
* Open Quantum Problems, Problem 6, https://oqp.iqoqi.oeaw.ac.at/nice-error-bases.
-/

@[expose] public section

open scoped Matrix

/--
A latin square of order `n` is an `n × n` matrix with entries in `Fin n` such that each symbol
appears exactly once in every row and exactly once in every column.
-/
structure LatinSquare (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) (Fin n)
  /-- Each row is a permutation of `Fin n`. -/
  row_injective : ∀ i, Function.Injective (mat i)
  /-- Each column is a permutation of `Fin n`. -/
  col_injective : ∀ j, Function.Injective (mat.transpose j)

namespace OpenQuantumProblem6

/-- A family of $d \times d$ unitary matrices indexed by a finite type $\iota$ of cardinality $d^2$
is a **unitary error basis** if its elements are orthogonal under the Hilbert–Schmidt inner
product: $\mathrm{tr}(U_i^\dagger U_j) = d\,\delta_{ij}$. -/
def IsUnitaryErrorBasis {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : ι → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  Fintype.card ι = d ^ 2 ∧
  ∀ i j : ι,
    ((U i : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U j : Matrix (Fin d) (Fin d) ℂ)).trace =
      if i = j then (d : ℂ) else 0

/-- A **nice error basis** (Knill [Kn96]) on $\mathbb{C}^d$ is a unitary error basis indexed by a
finite group $G$ of order $d^2$ satisfying $U_1 = I$ and $U_g U_h = \omega(g, h) U_{gh}$ for
scalar phases $\omega(g, h) \in \mathbb{C}$ of modulus $1$. -/
def IsNiceErrorBasis {d : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (U : G → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  IsUnitaryErrorBasis U ∧
  (U 1 : Matrix (Fin d) (Fin d) ℂ) = 1 ∧
  ∀ g h : G, ∃ ω : ℂ, ‖ω‖ = 1 ∧
    (U g : Matrix (Fin d) (Fin d) ℂ) * (U h : Matrix (Fin d) (Fin d) ℂ) =
      ω • (U (g * h) : Matrix (Fin d) (Fin d) ℂ)

/-- A $d \times d$ complex matrix is **monomial** (generalized permutation matrix) if each row
and each column has exactly one nonzero entry, i.e., $M_{i,j} = \delta_{j,\sigma(i)} c_i$ for a
permutation $\sigma$ and nonzero scalars $c_i$. -/
def IsMonomialMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin d)) (c : Fin d → ℂ),
    (∀ i, c i ≠ 0) ∧ ∀ i j, M i j = if j = σ i then c i else 0

/-- A family of unitary matrices is **monomial** if there exists a single unitary change of basis
$V$ conjugating every matrix in the family to a monomial matrix. Every shift-and-multiply basis
consists of monomial matrices, whereas a monomial unitary error basis need not be equivalent to a
shift-and-multiply basis. -/
def IsMonomialBasis {d : ℕ} {ι : Type} (U : ι → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∃ V : Matrix.unitaryGroup (Fin d) ℂ,
    ∀ i : ι,
      IsMonomialMatrix
        ((V : Matrix (Fin d) (Fin d) ℂ) * (U i : Matrix (Fin d) (Fin d) ℂ) *
          (V : Matrix (Fin d) (Fin d) ℂ)ᴴ)

/-- A $d \times d$ complex matrix $H$ is a **complex Hadamard matrix** if every entry has modulus $1$
and its rows are mutually orthogonal with squared norm $d$, i.e., $H H^\dagger = d I_d$. -/
def IsComplexHadamard {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i j : Fin d, ‖H i j‖ = 1) ∧ H * Hᴴ = (d : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- The permutation of `Fin d` given by row `j` of a Latin square `L`. -/
noncomputable def latinSquareRowPerm {d : ℕ} (L : LatinSquare d) (j : Fin d) : Equiv.Perm (Fin d) :=
  Equiv.ofBijective (fun k => L.mat j k) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨L.row_injective j, rfl⟩)

/-- The permutation matrix $P_j$ associated to row `j` of a Latin square `L`, sending $|k\rangle$
to $|L(j, k)\rangle$, i.e., $(P_j)_{r,k} = \delta_{r, L(j,k)}$. Because `L` is a Latin square,
$\{P_j\}_{j < d}$ is a Latin square of permutation matrices whose supports partition
`Fin d × Fin d`. -/
noncomputable def latinSquarePermMatrix {d : ℕ} (L : LatinSquare d) (j : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  (latinSquareRowPerm L j)⁻¹.permMatrix ℂ

/-- Entry formula for `latinSquarePermMatrix L j`. -/
theorem latinSquarePermMatrix_apply {d : ℕ} (L : LatinSquare d) (j r k : Fin d) :
    latinSquarePermMatrix L j r k = if r = L.mat j k then 1 else 0 := by
  simp only [latinSquarePermMatrix, Equiv.Perm.permMatrix, Equiv.Perm.inv_def,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by simpa [latinSquareRowPerm] using (Equiv.symm_apply_eq _).mp h1) h2
  · exact absurd ((Equiv.symm_apply_eq (latinSquareRowPerm L j)).mpr
      (by simpa [latinSquareRowPerm] using h2)) h1
  · rfl

/-- The $(i, j)$-th matrix $E_{ij} = P_j \operatorname{diag}(H^{(j)}_{i,0}, \dots,
H^{(j)}_{i,d-1})$ of a shift-and-multiply basis determined by a Latin square `L` and a family
`H` of complex Hadamard matrices ([We01], [KR03]). -/
noncomputable def shiftAndMultiplyMatrix {d : ℕ} (L : LatinSquare d)
    (H : Fin d → Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  latinSquarePermMatrix L j * Matrix.diagonal (H j i)

/-- Entry formula for `shiftAndMultiplyMatrix L H i j`: $(E_{ij})_{r, k} = H^{(j)}_{i, k}$ if
$r = L(j, k)$, and $0$ otherwise. -/
theorem shiftAndMultiplyMatrix_apply {d : ℕ} (L : LatinSquare d)
    (H : Fin d → Matrix (Fin d) (Fin d) ℂ) (i j r k : Fin d) :
    shiftAndMultiplyMatrix L H i j r k = if r = L.mat j k then H j i k else 0 := by
  simp [shiftAndMultiplyMatrix, Matrix.mul_apply, latinSquarePermMatrix_apply,
    Matrix.diagonal_apply]

/-- Every matrix in a shift-and-multiply basis is unitary. -/
theorem shiftAndMultiplyMatrix_mem_unitaryGroup {d : ℕ} (L : LatinSquare d)
    (H : Fin d → Matrix (Fin d) (Fin d) ℂ) (hH : ∀ j, IsComplexHadamard (H j))
    (i j : Fin d) :
    shiftAndMultiplyMatrix L H i j ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext k k'
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    shiftAndMultiplyMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (L.mat j k)
    (fun r _ hr => by simp [hr])
    (fun hmem => absurd (Finset.mem_univ _) hmem)]
  simp only [ite_true]
  by_cases hk : k = k'
  · subst hk
    have hnorm : ‖H j i k‖ = 1 := (hH j).1 i k
    have hmul : (starRingEnd ℂ) (H j i k) * H j i k = 1 := by
      calc
        (starRingEnd ℂ) (H j i k) * H j i k = ((‖H j i k‖ : ℂ) ^ (2 : ℕ)) := by
          simpa using (Complex.conj_mul' (H j i k))
        _ = 1 := by simp [hnorm]
    simpa using hmul
  · have hne : L.mat j k ≠ L.mat j k' := fun h => hk (L.row_injective j h)
    simp [hk, hne]

/-- The **shift-and-multiply unitary error basis** associated with a Latin square `L` and a
family `H` of $d$ complex Hadamard matrices of order $d$ (Werner [We01], Klappenecker–Rötteler
[KR03]). -/
noncomputable def shiftAndMultiplyBasis {d : ℕ} (L : LatinSquare d)
    (H : Fin d → Matrix (Fin d) (Fin d) ℂ) (hH : ∀ j, IsComplexHadamard (H j)) :
    Fin d × Fin d → Matrix.unitaryGroup (Fin d) ℂ :=
  fun p => ⟨shiftAndMultiplyMatrix L H p.1 p.2, shiftAndMultiplyMatrix_mem_unitaryGroup L H hH p.1 p.2⟩

/-- Two families of $d \times d$ unitary matrices $U$ and $U'$ are **equivalent as unitary error
bases** (UEB-equivalent, [We01], [KR03]) if there exist unitary matrices $A, B \in U(d)$, a
bijection $e : \iota \simeq \kappa$ relabeling the index sets, and unit-modulus phases
$c_i \in \mathbb{C}$ ($|c_i| = 1$) such that $U'_{e(i)} = c_i A U_i B$ for all $i$. -/
def UEBEquiv {d : ℕ} {ι κ : Type*}
    (U : ι → Matrix.unitaryGroup (Fin d) ℂ)
    (U' : κ → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∃ (A B : Matrix.unitaryGroup (Fin d) ℂ) (e : ι ≃ κ) (c : ι → ℂ),
    (∀ i, ‖c i‖ = 1) ∧
    ∀ i : ι,
      (U' (e i) : Matrix (Fin d) (Fin d) ℂ) =
        c i • ((A : Matrix (Fin d) (Fin d) ℂ) * (U i : Matrix (Fin d) (Fin d) ℂ) *
          (B : Matrix (Fin d) (Fin d) ℂ))

/-- A family of unitary matrices is of **shift-and-multiply type** if it is UEB-equivalent to the
shift-and-multiply basis constructed from some Latin square of order $d$ and some family of $d$
complex Hadamard matrices of order $d$. -/
def IsShiftAndMultiplyBasis {d : ℕ} {ι : Type*}
    (U : ι → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∃ (L : LatinSquare d) (H : Fin d → Matrix (Fin d) (Fin d) ℂ)
    (hH : ∀ j, IsComplexHadamard (H j)),
    UEBEquiv U (shiftAndMultiplyBasis L H hH)

/--
**Klappenecker–Rötteler non-monomiality theorem ([KR03]).**
There exist a positive dimension $d$, a finite index group $G$ of order $d^2$, and a nice error
basis $U : G \to U(d)$ that is not simultaneously unitarily conjugable to monomial matrices.
Because any nice error basis equivalent to a shift-and-multiply basis is monomial, this gives a
strictly stronger result than the negative answer to `is_every_nice_error_basis_shift_and_multiply`.
-/
theorem exists_non_monomial_nice_error_basis :
    ∃ (d : ℕ) (_ : 0 < d) (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G)
      (U : G → Matrix.unitaryGroup (Fin d) ℂ),
      IsNiceErrorBasis U ∧ ¬ IsMonomialBasis U := by
  sorry

/--
**Open Quantum Problem 6 (Schlingemann–Werner; solved negatively by Klappenecker–Rötteler [KR03]).**
Is every nice error basis equivalent (as a unitary error basis) to a shift-and-multiply basis?

No. Klappenecker and Rötteler [KR03] constructed nice error bases that are not UEB-equivalent to
any shift-and-multiply basis.
-/
theorem is_every_nice_error_basis_shift_and_multiply :
    ¬ ∀ (d : ℕ), 0 < d →
      ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
        (U : G → Matrix.unitaryGroup (Fin d) ℂ),
        IsNiceErrorBasis U → IsShiftAndMultiplyBasis U := by
  sorry

end OpenQuantumProblem6
