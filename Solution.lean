/-
SPDX-License-Identifier: Apache-2.0

The definitions and the statements are copied from Google DeepMind's formal-conjectures,
FormalConjectures/OpenQuantumProblems/6.lean and
FormalConjecturesForMathlib/Combinatorics/LatinSquare.lean at commit 384a0d0e
(Copyright 2026 The Formal Conjectures Authors, Apache-2.0).
So are the lemmas on monomial matrices before the namespace `NiceErrorBasis`.

The proof is by barislabs, whose AI agents wrote and reviewed it.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib

/-!
# A nice error basis that is not equivalent to a monomial one

Klappenecker and Rötteler, *On the monomiality of nice error bases* (arXiv:quant-ph/0301078),
answering Open Quantum Problem 6. Dimension `165 = 5 * 11 * 3`.

For an odd prime `p` the Weyl operators `W v` on `ℂ^p` are normalised by a unitary `U` of order
three (up to a phase) which acts on `(ℤ/p)²` as `M`. This gives a projective representation `rho`
of `H p = (ℤ/p)² ⋊ ℤ/3`. The basis is `D = rho₅ ⊗ rho₁₁ ⊗ W₃` on the index group `H 5 × H 11`, where
the last factor pairs the two rotation parts.

If `P * D g * Q` had at most one nonzero entry in some fixed column for all `g`, then by counting at
least `165` group elements would share an eigenvector. The translations among them are isotropic,
so at most `5 * 11`. If one of them has a nontrivial rotation part, the matching translation part is
trivial, because `M` has no invariant line mod `5` or `11`. That leaves at most `99`.

AI agents by Baris Ari.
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

/-- Scaling a monomial matrix by a nonzero scalar preserves monomiality. -/
theorem IsMonomialMatrix.smul {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : IsMonomialMatrix M) {a : ℂ} (ha : a ≠ 0) :
    IsMonomialMatrix (a • M) := by
  rcases hM with ⟨σ, c, hc, hMeq⟩
  refine ⟨σ, fun i => a * c i, fun i => mul_ne_zero ha (hc i), fun i j => ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, hMeq i j]
  split_ifs <;> simp

/-- The conjugate transpose of a monomial matrix is monomial. -/
theorem IsMonomialMatrix.conjTranspose {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : IsMonomialMatrix M) :
    IsMonomialMatrix Mᴴ := by
  rcases hM with ⟨σ, c, hc, hMeq⟩
  refine ⟨σ.symm, fun j => star (c (σ.symm j)), fun j => star_ne_zero.mpr (hc (σ.symm j)),
    fun j i => ?_⟩
  simp only [Matrix.conjTranspose_apply, hMeq i j, Equiv.eq_symm_apply, eq_comm]
  split_ifs with h
  · subst h; simp
  · simp

/-- The product of two monomial matrices is monomial. -/
theorem IsMonomialMatrix.mul {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℂ}
    (hM : IsMonomialMatrix M) (hN : IsMonomialMatrix N) :
    IsMonomialMatrix (M * N) := by
  rcases hM with ⟨σ, c, hc, hMeq⟩
  rcases hN with ⟨τ, e, he, hNeq⟩
  refine ⟨τ * σ, fun i => c i * e (σ i), fun i => mul_ne_zero (hc i) (he (σ i)), fun i k => ?_⟩
  simp only [Matrix.mul_apply, hMeq i, hNeq]
  rw [Finset.sum_eq_single (σ i)
    (fun j _ hj => by simp [hj])
    (fun hmem => absurd (Finset.mem_univ _) hmem)]
  rw [show (if σ i = σ i then c i else 0) = c i from by
    split_ifs <;> first | rfl | contradiction]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by simpa [Equiv.Perm.mul_apply] using h1) h2
  · exact absurd (by simpa [Equiv.Perm.mul_apply] using h2) h1
  · simp

/-- Every matrix in a shift-and-multiply basis is monomial. -/
theorem isMonomialMatrix_shiftAndMultiplyMatrix {d : ℕ} (L : LatinSquare d)
    (H : Fin d → Matrix (Fin d) (Fin d) ℂ) (hH : ∀ j, IsComplexHadamard (H j))
    (i j : Fin d) :
    IsMonomialMatrix (shiftAndMultiplyMatrix L H i j) := by
  let σ := (latinSquareRowPerm L j).symm
  refine ⟨σ, fun r => H j i (σ r), fun r => ?_, fun r k => ?_⟩
  · intro hz
    have := (hH j).1 i (σ r)
    simp [hz] at this
  · have heq : r = L.mat j k ↔ k = σ r := by
      change r = latinSquareRowPerm L j k ↔ k = (latinSquareRowPerm L j).symm r
      rw [eq_comm, ← Equiv.eq_symm_apply]
    simp only [shiftAndMultiplyMatrix_apply, heq]
    split_ifs with h
    · simp [h]
    · rfl

/-- Any nice error basis that is UEB-equivalent to a shift-and-multiply basis is monomial
([KR03, Section V]). -/
theorem isMonomialBasis_of_isNiceErrorBasis_of_isShiftAndMultiplyBasis {d : ℕ} {G : Type}
    [Group G] [Fintype G] [DecidableEq G] {U : G → Matrix.unitaryGroup (Fin d) ℂ}
    (hNice : IsNiceErrorBasis U) (hSM : IsShiftAndMultiplyBasis U) :
    IsMonomialBasis U := by
  rcases hSM with ⟨L, H, hH, A, B, e, c, hc, hEq⟩
  refine ⟨A, fun g => ?_⟩
  have hc_ne : ∀ x, c x ≠ 0 := fun x hz => by
    have := hc x
    simp [hz] at this
  have hc1_conj : star (c 1) = (c 1)⁻¹ := by
    have hmul : star (c 1) * c 1 = 1 := by
      calc
        star (c 1) * c 1 = ((‖c 1‖ : ℂ) ^ (2 : ℕ)) := by simpa using (Complex.conj_mul' (c 1))
        _ = 1 := by simp [hc 1]
    exact eq_inv_of_mul_eq_one_left hmul
  have h1 : (shiftAndMultiplyBasis L H hH (e 1) : Matrix (Fin d) (Fin d) ℂ) =
      c 1 • ((A : Matrix (Fin d) (Fin d) ℂ) * (B : Matrix (Fin d) (Fin d) ℂ)) := by
    simpa [hNice.2.1] using hEq 1
  have h1_star : ((shiftAndMultiplyBasis L H hH (e 1) : Matrix (Fin d) (Fin d) ℂ))ᴴ =
      (c 1)⁻¹ • ((B : Matrix (Fin d) (Fin d) ℂ)ᴴ * (A : Matrix (Fin d) (Fin d) ℂ)ᴴ) := by
    rw [h1, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hc1_conj]
  have hB : (B : Matrix (Fin d) (Fin d) ℂ) * (B : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp B.2
  have hprod :
      ((A : Matrix (Fin d) (Fin d) ℂ) * (U g : Matrix (Fin d) (Fin d) ℂ) *
          (A : Matrix (Fin d) (Fin d) ℂ)ᴴ) =
        ((c g)⁻¹ * c 1) •
          ((shiftAndMultiplyBasis L H hH (e g) : Matrix (Fin d) (Fin d) ℂ) *
            ((shiftAndMultiplyBasis L H hH (e 1) : Matrix (Fin d) (Fin d) ℂ))ᴴ) := by
    rw [hEq g, h1_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    have hcoeff : ((c g)⁻¹ * c 1) * (c g * (c 1)⁻¹) = 1 := by
      field_simp [hc_ne g, hc_ne 1]
    rw [show (c g)⁻¹ * c 1 * c g * (c 1)⁻¹ = ((c g)⁻¹ * c 1) * (c g * (c 1)⁻¹) by ring, hcoeff,
      one_smul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (B : Matrix (Fin d) (Fin d) ℂ)
      (B : Matrix (Fin d) (Fin d) ℂ)ᴴ, hB, Matrix.one_mul]
  rw [hprod]
  refine IsMonomialMatrix.smul
    (IsMonomialMatrix.mul
      (isMonomialMatrix_shiftAndMultiplyMatrix L H hH (e g).1 (e g).2)
      (IsMonomialMatrix.conjTranspose
        (isMonomialMatrix_shiftAndMultiplyMatrix L H hH (e 1).1 (e 1).2)))
    (mul_ne_zero (inv_ne_zero (hc_ne g)) (hc_ne 1))

end OpenQuantumProblem6

end

open Matrix Kronecker

namespace NiceErrorBasis

section

variable {p : ℕ} [Fact p.Prime]
local notation "ψ" => ZMod.stdAddChar (N := p)

/-- `A` equals `B` up to a phase. -/
def Ph {n : Type*} (A B : Matrix n n ℂ) : Prop := ∃ c : ℂ, ‖c‖ = 1 ∧ A = c • B

/-- A phase is nonzero. -/
theorem phase_ne {c : ℂ} (hc : ‖c‖ = 1) : c ≠ 0 := norm_ne_zero_iff.1 (hc ▸ one_ne_zero)

/-- Weyl operators on `ℂ^p`. -/
noncomputable def W (v : ZMod p × ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  of fun j k => if j = k + v.1 then ψ (v.2 * (k + 2⁻¹ * v.1)) else 0

/-- The order three symplectic map. -/
def M (v : ZMod p × ZMod p) : ZMod p × ZMod p := (-(v.1 + v.2), v.1)

/-- The Clifford unitary inducing `M`. -/
noncomputable def U : Matrix (ZMod p) (ZMod p) ℂ :=
  ((√p : ℝ) : ℂ)⁻¹ • of fun j k => ψ (2⁻¹ * k ^ 2 + j * k)

/-- Powers of `M` indexed by `ZMod 3`. -/
def act (i : ZMod 3) (v : ZMod p × ZMod p) : ZMod p × ZMod p :=
  if i = 0 then v else if i = 1 then M v else M (M v)

/-- Powers of `U` indexed by `ZMod 3`. -/
noncomputable def C (i : ZMod 3) : Matrix (ZMod p) (ZMod p) ℂ :=
  if i = 0 then 1 else if i = 1 then U else U * U

/-- Entries of the Weyl operators. -/
theorem W_apply (v : ZMod p × ZMod p) (j k : ZMod p) :
    W v j k = if j = k + v.1 then ψ (v.2 * (k + 2⁻¹ * v.1)) else 0 := rfl

/-- Entries of `U`. -/
theorem U_apply (j k : ZMod p) :
    U (p := p) j k = ((√p : ℝ) : ℂ)⁻¹ * ψ (2⁻¹ * k ^ 2 + j * k) := rfl

/-- Two is invertible modulo an odd prime. -/
theorem half (hp : p ≠ 2) : (2 : ZMod p) * 2⁻¹ = 1 := by
  apply mul_inv_cancel₀
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 h')

/-- The trivial Weyl operator. -/
theorem W_zero : W (p := p) 0 = 1 := by
  ext j k
  simp [W_apply, Matrix.one_apply]

/-- Weyl operators multiply up to a phase. -/
theorem W_mul (hp : p ≠ 2) (v w : ZMod p × ZMod p) :
    W v * W w = ψ (2⁻¹ * (v.2 * w.1 - w.2 * v.1)) • W (v + w) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.smul_apply, W_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  rw [Finset.sum_eq_single (k + w.1)]
  · by_cases h : j = k + w.1 + v.1
    · rw [ite_eq_left h, ite_eq_left rfl, ite_eq_left (by rw [h]; ring), ← AddChar.map_add_eq_mul,
        ← AddChar.map_add_eq_mul]
      congr 1
      linear_combination (-v.2 * w.1) * half hp
    · have h' : ¬ j = k + (v.1 + w.1) := fun h' => h (by rw [h']; ring)
      rw [ite_eq_right h, ite_eq_right h', zero_mul, mul_zero]
  · intro b _ hb
    simp [hb]
  · simp

/-- The adjoint of a Weyl operator. -/
theorem W_conj (hp : p ≠ 2) (v : ZMod p × ZMod p) : (W v)ᴴ = W (-v) := by
  ext j k
  simp only [conjTranspose_apply, W_apply, Prod.fst_neg, Prod.snd_neg]
  by_cases h : k = j + v.1
  · rw [ite_eq_left h, ite_eq_left (by rw [h]; ring), Complex.star_def, ← AddChar.map_neg_eq_conj]
    congr 1
    rw [h]
    linear_combination (-(v.2 * v.1)) * half hp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h']; ring))]
    simp

/-- Weyl operators are unitary. -/
theorem W_unitary (hp : p ≠ 2) (v : ZMod p × ZMod p) : (W v)ᴴ * W v = 1 := by
  rw [W_conj hp, W_mul hp]
  simp [W_zero, mul_comm]

/-- Nontrivial Weyl operators have trace zero. -/
theorem trace_W {v : ZMod p × ZMod p} (hv : v ≠ 0) : (W v).trace = 0 := by
  simp only [trace, diag_apply, W_apply, left_eq_add]
  by_cases h : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h h2)
    have := AddChar.sum_mulShift (R := ZMod p) v.2 (ZMod.isPrimitive_stdAddChar p)
    simpa [h, h2, mul_comm] using this
  · simp [h]

/-- `U` normalises the Weyl operators through `M`. -/
theorem U_W (hp : p ≠ 2) (v : ZMod p × ZMod p) : U * W v = W (M v) * U := by
  ext j k
  simp only [Matrix.mul_apply, W_apply, U_apply, M]
  rw [Finset.sum_eq_single (k + v.1), Finset.sum_eq_single (j + (v.1 + v.2))]
  · rw [ite_eq_left rfl, ite_eq_left (by ring), mul_left_comm, mul_assoc, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 2
    linear_combination (k * v.1 + v.1 * (v.1 + v.2)) * half hp
  · intro b _ hb
    rw [ite_eq_right (fun h => hb (by rw [h]; ring)), zero_mul]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- `U` is unitary, by orthogonality of characters. -/
theorem U_unitary : (U (p := p))ᴴ * U = 1 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hs : (((√p : ℝ) : ℂ))⁻¹ * ((√p : ℝ) : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  rw [mul_eq_one_comm]
  ext j k
  have := AddChar.sum_mulShift (R := ZMod p) (j - k) (ZMod.isPrimitive_stdAddChar p)
  have e (x : ZMod p) : U j x * (U (p := p))ᴴ x k = (p : ℂ)⁻¹ * ψ (x * (j - k)) := by
    rw [conjTranspose_apply, U_apply, U_apply, Complex.star_def, map_mul, map_inv₀,
      Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, mul_mul_mul_comm, hs,
      ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun x _ => e x), ← Finset.mul_sum, this]
  by_cases h : j = k <;> simp [h, sub_eq_zero, Matrix.one_apply, ZMod.card, hp0]

/-- Schur's lemma for the Weyl operators. -/
theorem schur (A : Matrix (ZMod p) (ZMod p) ℂ) (h : ∀ v, A * W v = W v * A) : A = A 0 0 • 1 := by
  have L (v : ZMod p × ZMod p) (j k) :
      (A * W v) j k = A j (k + v.1) * ψ (v.2 * (k + 2⁻¹ * v.1)) := by
    simp only [Matrix.mul_apply, W_apply]
    rw [Finset.sum_eq_single (k + v.1)] <;> simp +contextual
  have R (v : ZMod p × ZMod p) (j k) :
      (W v * A) j k = ψ (v.2 * (j - v.1 + 2⁻¹ * v.1)) * A (j - v.1) k := by
    simp only [Matrix.mul_apply, W_apply]
    rw [Finset.sum_eq_single (j - v.1)]
    · simp
    · intro b _ hb
      rw [ite_eq_right (fun h => hb (by rw [h]; ring)), zero_mul]
    · simp
  ext j k
  by_cases hjk : j = k
  · subst hjk
    have := congrFun (congrFun (h (j, 0)) j) 0
    rw [L, R] at this
    simpa using this
  · have := congrFun (congrFun (h (0, 1)) j) k
    rw [L, R] at this
    simp only [add_zero, mul_zero, one_mul, sub_zero] at this
    have hne : ψ k - ψ j ≠ 0 := fun h0 =>
      hjk (ZMod.injective_stdAddChar (sub_eq_zero.1 h0)).symm
    have h0 : A j k * (ψ k - ψ j) = 0 := by linear_combination this
    simp [hjk, (mul_eq_zero.1 h0).resolve_right hne]

/-- `M` has order three. -/
theorem M3 (v : ZMod p × ZMod p) : M (M (M v)) = v := by
  ext <;> simp [M]

/-- `U` has order three up to a phase. -/
theorem U3 (hp : p ≠ 2) : Ph (U (p := p) * U * U) 1 := by
  have hc := schur (U (p := p) * U * U) (fun v => by
    rw [Matrix.mul_assoc, U_W hp, ← Matrix.mul_assoc, Matrix.mul_assoc U, U_W hp,
      ← Matrix.mul_assoc, U_W hp, M3]
    simp only [Matrix.mul_assoc])
  refine ⟨_, ?_, hc⟩
  set c : ℂ := (U * U * U : Matrix (ZMod p) (ZMod p) ℂ) 0 0
  have hu : (U (p := p) * U * U)ᴴ * (U * U * U) = 1 := by
    have e := U_unitary (p := p)
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ U (U * U), e, Matrix.one_mul, ← Matrix.mul_assoc _ U U, e,
      Matrix.one_mul, e]
  rw [hc] at hu
  have := congrFun (congrFun hu 0) 0
  simp at this
  have h2 : ‖c‖ ^ 2 = 1 := by
    rw [Complex.mul_conj'] at this; exact_mod_cast this
  nlinarith [norm_nonneg c]

/-- `M` is additive. -/
theorem M_add (v w : ZMod p × ZMod p) : M (v + w) = M v + M w := by
  ext <;> simp [M]; ring

/-- The rotations are additive. -/
theorem act_add (i) (v w : ZMod p × ZMod p) : act i (v + w) = act i v + act i w := by
  unfold act; split_ifs <;> simp [M_add]

/-- The elements of `ZMod 3`. -/
theorem three (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

/-- Rotation by `0`. -/
theorem act_zero (v : ZMod p × ZMod p) : act 0 v = v := rfl

/-- The rotations form an action of `ZMod 3`. -/
theorem act_act (i j) (v : ZMod p × ZMod p) : act (i + j) v = act i (act j v) := by
  rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl <;>
    first | rfl | exact (M3 _).symm

/-- The power `0` of `U`. -/
theorem C_zero : C (p := p) 0 = 1 := rfl
/-- The power `1` of `U`. -/
theorem C_one : C (p := p) 1 = U := rfl
/-- The power `2` of `U`. -/
theorem C_two : C (p := p) 2 = U * U := rfl

/-- Powers of `U` multiply up to a phase. -/
theorem C_mul (hp : p ≠ 2) (i j) : Ph (C (p := p) i * C j) (C (i + j)) := by
  have e1 : (1 : ZMod 3) + 1 = 2 := rfl
  have e2 : (1 : ZMod 3) + 2 = 0 := rfl
  have e3 : (2 : ZMod 3) + 1 = 0 := rfl
  have e4 : (2 : ZMod 3) + 2 = 1 := rfl
  obtain ⟨c, hc, h⟩ := U3 hp
  have h4 : U (p := p) * U * (U * U) = c • U := by
    rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul]
  rcases three i with rfl | rfl | rfl <;> rcases three j with rfl | rfl | rfl <;>
    simp only [add_zero, zero_add, e1, e2, e3, e4, C_zero, C_one, C_two, Matrix.one_mul,
      Matrix.mul_one, h4, ← Matrix.mul_assoc] <;>
    first
    | exact ⟨1, norm_one, (one_smul _ _).symm⟩
    | exact ⟨c, hc, h⟩
    | exact ⟨c, hc, rfl⟩

/-- Powers of `U` normalise the Weyl operators. -/
theorem C_W (hp : p ≠ 2) (i) (v : ZMod p × ZMod p) : C i * W v = W (act i v) * C i := by
  unfold C act
  split_ifs
  · simp
  · exact U_W hp v
  · rw [Matrix.mul_assoc, U_W hp, ← Matrix.mul_assoc, U_W hp, Matrix.mul_assoc]

/-- Powers of `U` are unitary. -/
theorem C_unitary (i) : (C (p := p) i)ᴴ * C i = 1 := by
  unfold C
  split_ifs
  · simp
  · exact U_unitary
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U U, U_unitary, Matrix.one_mul,
      U_unitary]

end

section

set_option linter.unusedSectionVars false
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- The group `(ℤ/p)² ⋊ ℤ/3`. -/
@[ext] structure H (p : ℕ) where
  /-- The translation part. -/
  v : ZMod p × ZMod p
  /-- The rotation part. -/
  i : ZMod 3
deriving DecidableEq

/-- `H p` as a product of types. -/
def H.equiv (p : ℕ) : H p ≃ (ZMod p × ZMod p) × ZMod 3 :=
  ⟨fun g => (g.v, g.i), fun g => ⟨g.1, g.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : Fintype (H p) := Fintype.ofEquiv _ (H.equiv p).symm

/-- The order of `H p`. -/
theorem card_H : Fintype.card (H p) = p * p * 3 := by
  rw [Fintype.card_congr (H.equiv p)]
  simp [ZMod.card]

instance : Mul (H p) := ⟨fun g h => ⟨g.v + act g.i h.v, g.i + h.i⟩⟩
instance : One (H p) := ⟨⟨0, 0⟩⟩
instance : Inv (H p) := ⟨fun g => ⟨-act (-g.i) g.v, -g.i⟩⟩

/-- Translation part of a product. -/
theorem mul_fst (g h : H p) : (g * h).v = g.v + act g.i h.v := rfl
/-- Rotation part of a product. -/
theorem mul_snd (g h : H p) : (g * h).i = g.i + h.i := rfl
/-- Translation part of the identity. -/
theorem one_fst : (1 : H p).v = 0 := rfl
/-- Rotation part of the identity. -/
theorem one_snd : (1 : H p).i = 0 := rfl
/-- Translation part of an inverse. -/
theorem inv_fst (g : H p) : (g⁻¹).v = -act (-g.i) g.v := rfl
/-- Rotation part of an inverse. -/
theorem inv_snd (g : H p) : (g⁻¹).i = -g.i := rfl

instance : Group (H p) := Group.ofLeftAxioms
  (fun a b c => H.ext (by simp only [mul_fst, mul_snd, act_add, act_act, add_assoc])
    (by simp only [mul_snd, add_assoc]))
  (fun a => H.ext (by simp only [mul_fst, one_fst, one_snd, act_zero, zero_add])
    (by simp only [mul_snd, one_snd, zero_add]))
  (fun a => H.ext (by simp only [mul_fst, inv_fst, inv_snd, one_fst, neg_add_cancel])
    (by simp only [mul_snd, inv_snd, one_snd, neg_add_cancel]))

/-- The projective representation of `H p` on `ℂ^p`. -/
noncomputable def rho (g : H p) : Matrix (ZMod p) (ZMod p) ℂ := W g.v * C g.i

/-- `rho` preserves the identity. -/
theorem rho_one : rho (1 : H p) = 1 := by
  rw [rho, one_fst, one_snd, W_zero, C_zero, Matrix.one_mul]

/-- `rho` is multiplicative up to a phase. -/
theorem rho_mul (hp : p ≠ 2) (g h : H p) : Ph (rho g * rho h) (rho (g * h)) := by
  obtain ⟨c, hc, e⟩ := C_mul hp g.i h.i
  refine ⟨c * ZMod.stdAddChar (2⁻¹ * (g.v.2 * (act g.i h.v).1 - (act g.i h.v).2 * g.v.1)), ?_, ?_⟩
  rotate_left
  · rw [rho, rho, rho, mul_fst, mul_snd, Matrix.mul_assoc, ← Matrix.mul_assoc (C g.i), C_W hp,
      Matrix.mul_assoc, e, ← Matrix.mul_assoc, W_mul hp, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul]
  · rw [norm_mul, hc, one_mul, AddChar.norm_apply]

/-- `rho` is unitary. -/
theorem rho_unitary (hp : p ≠ 2) (g : H p) : (rho g)ᴴ * rho g = 1 := by
  rw [rho, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (W _), W_unitary hp,
    Matrix.one_mul, C_unitary]

instance fact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The index group, of order `(3pq)²`. -/
abbrev G (p q : ℕ) := H p × H q

/-- The error basis in dimension `3pq`. -/
noncomputable def D (g : G p q) : Matrix (ZMod p × ZMod q × ZMod 3) (ZMod p × ZMod q × ZMod 3) ℂ :=
  rho g.1 ⊗ₖ (rho g.2 ⊗ₖ W (p := 3) (g.1.i, g.2.i))

/-- The basis contains the identity. -/
theorem D_one : D (1 : G p q) = 1 := by
  have : ((1 : G p q).1.i, (1 : G p q).2.i) = (0 : ZMod 3 × ZMod 3) := rfl
  rw [D, this, W_zero, Prod.fst_one, Prod.snd_one, rho_one, rho_one, one_kronecker_one,
    one_kronecker_one]

/-- The basis is multiplicative up to a phase. -/
theorem D_mul (hp : p ≠ 2) (hq : q ≠ 2) (g h : G p q) : Ph (D g * D h) (D (g * h)) := by
  obtain ⟨a, ha, ea⟩ := rho_mul hp g.1 h.1
  obtain ⟨b, hb, eb⟩ := rho_mul hq g.2 h.2
  have ec := W_mul (p := 3) (by norm_num) (g.1.i, g.2.i) (h.1.i, h.2.i)
  refine ⟨a * (b * ZMod.stdAddChar (2⁻¹ * (g.2.i * h.1.i - h.2.i * g.1.i))), ?_, ?_⟩
  rotate_left
  · rw [D, D, ← mul_kronecker_mul, ← mul_kronecker_mul, ea, eb, ec, smul_kronecker,
      smul_kronecker, kronecker_smul, smul_smul, kronecker_smul,
      kronecker_smul, smul_smul, mul_assoc]
    rfl
  · simp only [norm_mul, ha, hb, AddChar.norm_apply, one_mul]

/-- The basis is unitary. -/
theorem D_unitary (hp : p ≠ 2) (hq : q ≠ 2) (g : G p q) : (D g)ᴴ * D g = 1 := by
  rw [D, conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul, rho_unitary hp, rho_unitary hq, W_unitary (by norm_num),
    one_kronecker_one, one_kronecker_one]

/-- Nontrivial basis elements have trace zero. -/
theorem trace_D (g : G p q) (hg : g ≠ 1) : (D g).trace = 0 := by
  rw [D, trace_kronecker, trace_kronecker]
  by_cases h : ((g.1.i, g.2.i) : ZMod 3 × ZMod 3) = 0
  · have h1 : g.1.i = 0 := congrArg Prod.fst h
    have h2 : g.2.i = 0 := congrArg Prod.snd h
    by_cases h3 : g.1.v = 0
    · have h4 : g.2.v ≠ 0 := fun h4 => hg (Prod.ext (H.ext h3 h1) (H.ext h4 h2))
      rw [rho, rho, h2, C_zero, Matrix.mul_one, trace_W h4, zero_mul, mul_zero]
    · rw [rho, h1, C_zero, Matrix.mul_one, trace_W h3, zero_mul]
  · rw [trace_W h, mul_zero, mul_zero]

end

section

/-- The symplectic form. -/
def f {p : ℕ} (v w : ZMod p × ZMod p) : ZMod p := v.2 * w.1 - w.2 * v.1

/-- An isotropic set has at most `p` elements. -/
theorem card_isotropic {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p × ZMod p))
    (h : ∀ v ∈ A, ∀ w ∈ A, f v w = 0) : A.card ≤ p := by
  have key (g : ZMod p × ZMod p → ZMod p) (hg : Set.InjOn g A) : A.card ≤ p := by
    have := Finset.card_le_card_of_injOn (t := Finset.univ) g (fun _ _ => Finset.mem_univ _) hg
    rwa [Finset.card_univ, ZMod.card] at this
  by_cases h1 : ∃ a ∈ A, a.1 ≠ 0
  · obtain ⟨a, ha, h1⟩ := h1
    refine key Prod.fst fun v hv w hw e => Prod.ext e ?_
    have hv := h a ha v hv
    have hw := h a ha w hw
    unfold f at hv hw
    refine mul_right_cancel₀ h1 ?_
    linear_combination hw - hv + a.2 * e
  · push Not at h1
    exact key Prod.snd fun v hv w hw e => Prod.ext ((h1 v hv).trans (h1 w hw).symm) e

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- No nonzero vector mod 5 is orthogonal to its image under the order three map. -/
theorem aniso5 : ∀ i : ZMod 3, i ≠ 0 → ∀ a : ZMod 5 × ZMod 5, f a (act i a) = 0 → a = 0 := by
  decide +kernel

/-- The same statement mod 11. -/
theorem aniso11 : ∀ i : ZMod 3, i ≠ 0 → ∀ a : ZMod 11 × ZMod 11, f a (act i a) = 0 → a = 0 := by
  decide +kernel

/-- Matrices commuting up to `z` with a common eigenvector force `z = 1`. -/
theorem common_eigen {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} {z a b : ℂ}
    {u : n → ℂ} (hu : u ≠ 0) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (h : A * B = z • (B * A))
    (ha : A *ᵥ u = a • u) (hb : B *ᵥ u = b • u) : z = 1 := by
  have nz {X : Matrix n n ℂ} {x : ℂ} (hX : Xᴴ * X = 1) (hx : X *ᵥ u = x • u) : x ≠ 0 := by
    rintro rfl
    apply hu
    rw [← one_mulVec u, ← hX, ← mulVec_mulVec, hx, zero_smul, mulVec_zero]
  have e := congrArg (· *ᵥ u) h
  simp only [smul_mulVec, ← mulVec_mulVec, ha, hb, mulVec_smul, smul_smul] at e
  have e2 : (b * a - z * (a * b)) • u = 0 := by rw [sub_smul, e, sub_self]
  have e3 := (smul_eq_zero.1 e2).resolve_right hu
  have : (a * b) * (1 - z) = 0 := by linear_combination e3
  have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero (nz hA ha) (nz hB hb))
  linear_combination -this

end

section

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- The elements of `G p q` that have `u` as an eigenvector. -/
noncomputable def S (hp : p ≠ 2) (hq : q ≠ 2) (u : ZMod p × ZMod q × ZMod 3 → ℂ) (hu : u ≠ 0) :
    Subgroup (G p q) where
  carrier := {g | ∃ c : ℂ, D g *ᵥ u = c • u}
  one_mem' := ⟨1, by rw [D_one, one_mulVec, one_smul]⟩
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨c, hc, e⟩ := D_mul hp hq g h
    refine ⟨c⁻¹ * (b * a), ?_⟩
    rw [← inv_smul_smul₀ (phase_ne hc) (D (g * h)), ← e, smul_mulVec, ← mulVec_mulVec, hb,
      mulVec_smul, ha, smul_smul, smul_smul, mul_assoc]
  inv_mem' := by
    rintro g ⟨a, ha⟩
    obtain ⟨c, hc, e⟩ := D_mul hp hq g⁻¹ g
    rw [inv_mul_cancel, D_one] at e
    have h := congrArg (· *ᵥ u) e
    simp only [← mulVec_mulVec, ha, mulVec_smul, smul_mulVec, one_mulVec] at h
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at h
      exact (smul_ne_zero (phase_ne hc) hu) h.symm
    exact ⟨a⁻¹ * c, by rw [mul_smul, ← h, inv_smul_smul₀ ha0]⟩

/-- The translation part of `G p q`. -/
def pure (v : ZMod p × ZMod p) (w : ZMod q × ZMod q) : G p q := (⟨v, 0⟩, ⟨w, 0⟩)

/-- Translations multiply componentwise. -/
theorem pure_mul (v v' : ZMod p × ZMod p) (w w' : ZMod q × ZMod q) :
    pure v w * pure v' w' = pure (v + v') (w + w') := rfl

/-- Powers of a translation. -/
theorem pure_pow (v : ZMod p × ZMod p) (w : ZMod q × ZMod q) (n : ℕ) :
    pure v w ^ n = pure (n • v) (n • w) := by
  induction n with
  | zero => simp only [pow_zero, zero_smul]; rfl
  | succ n ih => rw [pow_succ, ih, pure_mul, succ_nsmul, succ_nsmul]

/-- Conjugation rotates a translation. -/
theorem conj_pure (g : G p q) (v : ZMod p × ZMod p) (w : ZMod q × ZMod q) :
    g * pure v w * g⁻¹ = pure (act g.1.i v) (act g.2.i w) := by
  rw [mul_inv_eq_iff_eq_mul]
  exact Prod.ext (H.ext (add_comm _ _) (add_comm _ _)) (H.ext (add_comm _ _) (add_comm _ _))

/-- The basis element of a translation. -/
theorem D_pure (v : ZMod p × ZMod p) (w : ZMod q × ZMod q) :
    D (pure v w) = W v ⊗ₖ (W w ⊗ₖ (1 : Matrix (ZMod 3) (ZMod 3) ℂ)) := by
  have h : (((0 : ZMod 3), (0 : ZMod 3))) = 0 := rfl
  simp only [D, pure, rho, C_zero, Matrix.mul_one, h, W_zero]

/-- Weyl operators commute up to the symplectic form. -/
theorem W_comm (hp : p ≠ 2) (v w : ZMod p × ZMod p) :
    W v * W w = ZMod.stdAddChar (f v w) • (W w * W v) := by
  rw [W_mul hp, W_mul hp, smul_smul, ← AddChar.map_add_eq_mul, add_comm w v]
  congr 2
  unfold f
  linear_combination (v.2 * w.1 - w.2 * v.1) * half hp

/-- Translations that share an eigenvector are orthogonal for the symplectic form. -/
theorem iso (hp : p ≠ 2) (hq : q ≠ 2) {u} (hu : u ≠ 0) {v v' w w'}
    (h : pure v w ∈ S (p := p) (q := q) hp hq u hu) (h' : pure v' w' ∈ S hp hq u hu) :
    ZMod.stdAddChar (f v v') * ZMod.stdAddChar (f w w') = (1 : ℂ) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine common_eigen hu (D_unitary hp hq _) (D_unitary hp hq _) ?_ ha hb
  rw [D_pure, D_pure, ← mul_kronecker_mul, ← mul_kronecker_mul, W_comm hp, W_comm hq,
    smul_kronecker, smul_kronecker, kronecker_smul, smul_smul, ← mul_kronecker_mul,
    ← mul_kronecker_mul]

/-- Orthogonality in the first factor. -/
theorem iso_left (hp : p ≠ 2) (hq : q ≠ 2) {u} (hu : u ≠ 0) {v v' : ZMod p × ZMod p}
    (h : pure v 0 ∈ S (q := q) hp hq u hu) (h' : pure v' 0 ∈ S (q := q) hp hq u hu) :
    f v v' = 0 :=
  ZMod.injective_stdAddChar (by simpa [f] using iso hp hq hu h h')

/-- Orthogonality in the second factor. -/
theorem iso_right (hp : p ≠ 2) (hq : q ≠ 2) {u} (hu : u ≠ 0) {v v' : ZMod q × ZMod q}
    (h : pure 0 v ∈ S (p := p) hp hq u hu) (h' : pure 0 v' ∈ S (p := p) hp hq u hu) :
    f v v' = 0 :=
  ZMod.injective_stdAddChar (by simpa [f] using iso hp hq hu h h')

/-- Rotations fix zero. -/
theorem act_apply_zero (i : ZMod 3) : act i (0 : ZMod p × ZMod p) = 0 := by
  have := act_add i (0 : ZMod p × ZMod p) 0
  rwa [add_zero, left_eq_add] at this

/-- Counting the elements that share an eigenvector. -/
theorem card_S_le (hp : p ≠ 2) (hq : q ≠ 2) {u} (hu : u ≠ 0)
    (hsplit : ∀ v w, pure v w ∈ S hp hq u hu →
      pure v 0 ∈ S hp hq u hu ∧ pure 0 w ∈ S hp hq u hu)
    (ap : ∀ i : ZMod 3, i ≠ 0 → ∀ a : ZMod p × ZMod p, f a (act i a) = 0 → a = 0)
    (aq : ∀ i : ZMod 3, i ≠ 0 → ∀ a : ZMod q × ZMod q, f a (act i a) = 0 → a = 0) :
    Nat.card (S hp hq u hu) ≤ max (p * q) (max (9 * p) (9 * q)) := by
  classical
  set T := S hp hq u hu with hT
  obtain ⟨A, mA⟩ : ∃ A : Finset (ZMod p × ZMod p), ∀ v, v ∈ A ↔ pure v 0 ∈ T :=
    ⟨_, fun v => Finset.mem_filter_univ v⟩
  obtain ⟨B, mB⟩ : ∃ B : Finset (ZMod q × ZMod q), ∀ w, w ∈ B ↔ pure 0 w ∈ T :=
    ⟨_, fun v => Finset.mem_filter_univ v⟩
  obtain ⟨s, ms, hs⟩ : ∃ s : Finset (G p q), (∀ g, g ∈ s ↔ g ∈ T) ∧ Nat.card T = s.card :=
    ⟨_, fun v => Finset.mem_filter_univ v, by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]⟩
  let t : G p q → ZMod 3 × ZMod 3 := fun g => (g.1.i, g.2.i)
  have hA : A.card ≤ p := card_isotropic A fun v hv w hw =>
    iso_left hp hq hu ((mA v).1 hv) ((mA w).1 hw)
  have hB : B.card ≤ q := card_isotropic B fun v hv w hw =>
    iso_right hp hq hu ((mB v).1 hv) ((mB w).1 hw)
  have h0 : (s.filter fun g => t g = 0).card ≤ A.card * B.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun g => (g.1.v, g.2.v)) (fun g hg => ?_)
      fun g hg g' hg' e => ?_
    · obtain ⟨hg, h0⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hg)
      have e : g = pure g.1.v g.2.v :=
        Prod.ext (H.ext rfl (congrArg Prod.fst h0)) (H.ext rfl (congrArg Prod.snd h0))
      have := hsplit g.1.v g.2.v (e ▸ (ms g).1 hg)
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨(mA _).2 this.1, (mB _).2 this.2⟩)
    · have h0 := (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).2
      have h0' := (Finset.mem_filter.1 (Finset.mem_coe.1 hg')).2
      exact Prod.ext
        (H.ext (congrArg Prod.fst e) (congrArg Prod.fst (h0.trans h0'.symm)))
        (H.ext (congrArg Prod.snd e) (congrArg Prod.snd (h0.trans h0'.symm)))
  have hfib : s.card ≤ A.card * B.card * 9 := by
    have h9 : (s.image t).card ≤ 9 := (Finset.card_le_univ _).trans (by simp [ZMod.card])
    refine (Finset.card_le_mul_card_image s (A.card * B.card) (f := t) fun a ha => ?_).trans
      (Nat.mul_le_mul_left _ h9)
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 ha
    refine le_trans (Finset.card_le_card_of_injOn (fun g => g * g₀⁻¹) (fun g hg => ?_)
      (mul_left_injective _).injOn) h0
    obtain ⟨hg, e⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hg)
    refine Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨(ms _).2 (T.mul_mem ((ms g).1 hg) (T.inv_mem ((ms g₀).1 hg₀))), ?_⟩)
    have e1 : g.1.i = g₀.1.i := congrArg Prod.fst e
    have e2 : g.2.i = g₀.2.i := congrArg Prod.snd e
    refine Prod.ext ?_ ?_
    · exact (congrArg (· + -g₀.1.i) e1).trans (add_neg_cancel _)
    · exact (congrArg (· + -g₀.2.i) e2).trans (add_neg_cancel _)
  rw [hs]
  by_cases h1 : ∃ g ∈ T, g.1.i ≠ 0
  · obtain ⟨g, hg, h1⟩ := h1
    have z (a) (ha : a ∈ A) : a = 0 := by
      have ha := (mA a).1 ha
      have hc := T.mul_mem (T.mul_mem hg ha) (T.inv_mem hg)
      rw [conj_pure, act_apply_zero] at hc
      exact ap _ h1 a (iso_left hp hq hu ha hc)
    have : A.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => (z a ha).trans (z b hb).symm
    have : A.card * B.card * 9 ≤ 1 * q * 9 := by gcongr
    exact le_max_of_le_right (le_max_of_le_right (by omega))
  by_cases h2 : ∃ g ∈ T, g.2.i ≠ 0
  · obtain ⟨g, hg, h2⟩ := h2
    have z (a) (ha : a ∈ B) : a = 0 := by
      have ha := (mB a).1 ha
      have hc := T.mul_mem (T.mul_mem hg ha) (T.inv_mem hg)
      rw [conj_pure, act_apply_zero] at hc
      exact aq _ h2 a (iso_right hp hq hu ha hc)
    have : B.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => (z a ha).trans (z b hb).symm
    have : A.card * B.card * 9 ≤ p * 1 * 9 := by gcongr
    exact le_max_of_le_right (le_max_of_le_left (by omega))
  push Not at h1 h2
  have : s.filter (fun g => t g = 0) = s := Finset.filter_true_of_mem fun g hg =>
    Prod.ext (h1 g ((ms g).1 hg)) (h2 g ((ms g).1 hg))
  rw [this] at h0
  exact le_max_of_le_left (h0.trans (Nat.mul_le_mul hA hB))

/-- If no more than `3pq - 1` group elements can share an eigenvector, no change of bases puts
a column of the basis into monomial form. -/
theorem not_monomial_of_card (hp : p ≠ 2) (hq : q ≠ 2)
    (hS : ∀ u hu, Nat.card (S (p := p) (q := q) hp hq u hu) < 3 * p * q)
    (P Q : Matrix (ZMod p × ZMod q × ZMod 3) (ZMod p × ZMod q × ZMod 3) ℂ)
    (hP : IsUnit P) (hQ : IsUnit Q) (j : ZMod p × ZMod q × ZMod 3) :
    ¬ ∀ g : G p q, ∃ i, ∀ k, k ≠ i → (P * D g * Q) k j = 0 := by
  classical
  intro h
  choose σ hσ using h
  obtain ⟨u, hu'⟩ : ∃ u, u = Q *ᵥ Pi.single j 1 := ⟨_, rfl⟩
  have hu : u ≠ 0 := by
    intro h0
    have := (mulVec_injective_of_isUnit hQ) ((hu'.symm.trans h0).trans (mulVec_zero Q).symm)
    have := congrFun this j
    simp at this
  have hcol (g : G p q) : P *ᵥ (D g *ᵥ u) = (P * D g * Q) (σ g) j • Pi.single (σ g) 1 := by
    rw [hu', mulVec_mulVec, mulVec_mulVec]
    ext k
    rw [mulVec_single_one, Pi.smul_apply, col_apply]
    by_cases hk : k = σ g
    · subst hk; simp
    · simp [hσ g k hk, hk]
  have hdet (g : G p q) : D g *ᵥ u ≠ 0 := fun h0 => hu (by
    rw [← one_mulVec u, ← D_unitary hp hq g, ← mulVec_mulVec, h0, mulVec_zero])
  have hc (g : G p q) : (P * D g * Q) (σ g) j ≠ 0 := fun h0 => hdet g
    (mulVec_injective_of_isUnit hP (by rw [hcol, h0, zero_smul, mulVec_zero]))
  obtain ⟨s, ms, hs⟩ : ∃ s : Finset (G p q), (∀ g, g ∈ s ↔ g ∈ S hp hq u hu) ∧
      Nat.card (S hp hq u hu) = s.card :=
    ⟨_, fun v => Finset.mem_filter_univ v, by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]⟩
  have hfib : Fintype.card (G p q) ≤ s.card * Fintype.card (ZMod p × ZMod q × ZMod 3) := by
    refine (Finset.card_le_mul_card_image (f := σ) Finset.univ s.card fun a ha => ?_).trans
      (Nat.mul_le_mul_left _ (Finset.card_le_univ _))
    obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.1 ha
    refine Finset.card_le_card_of_injOn (fun g => g₀⁻¹ * g) (fun g hg => ?_)
      (mul_right_injective _).injOn
    have e : σ g = σ g₀ := (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).2
    refine Finset.mem_coe.2 ((ms _).2 ?_)
    have h1 : D g *ᵥ u = ((P * D g * Q) (σ g) j * ((P * D g₀ * Q) (σ g₀) j)⁻¹) • (D g₀ *ᵥ u) := by
      apply mulVec_injective_of_isUnit hP
      rw [mulVec_smul, hcol, hcol, smul_smul, inv_mul_cancel_right₀ (hc g₀), e]
    obtain ⟨c, hc1, e1⟩ := D_mul hp hq g₀⁻¹ g
    obtain ⟨d, hd1, e2⟩ := D_mul hp hq g₀⁻¹ g₀
    rw [inv_mul_cancel, D_one] at e2
    refine ⟨c⁻¹ * ((P * D g * Q) (σ g) j * ((P * D g₀ * Q) (σ g₀) j)⁻¹ * d), ?_⟩
    rw [← inv_smul_smul₀ (phase_ne hc1) (D (g₀⁻¹ * g)), ← e1, smul_mulVec, ← mulVec_mulVec, h1,
      mulVec_smul, mulVec_mulVec, e2, smul_mulVec, one_mulVec, smul_smul, smul_smul, mul_assoc]
  have hlt := hS u hu
  rw [hs] at hlt
  rw [Fintype.card_prod, card_H, card_H, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card,
    ZMod.card] at hfib
  have hpos : 0 < p * (q * 3) := by
    have := (Fact.out : p.Prime).pos; have := (Fact.out : q.Prime).pos; positivity
  have := Nat.mul_lt_mul_of_pos_right hlt hpos
  have e : p * p * 3 * (q * q * 3) = 3 * p * q * (p * (q * 3)) := by ring
  omega

end

section

/-- Powers `66` and `45` split a translation into its two components. -/
theorem pow_split (v : ZMod 5 × ZMod 5) (w : ZMod 11 × ZMod 11) :
    pure v w ^ 66 = pure v 0 ∧ pure v w ^ 45 = pure 0 w := by
  have hv : (66 : ℕ) • v = v ∧ (45 : ℕ) • v = 0 := by revert v; decide +kernel
  have hw : (66 : ℕ) • w = 0 ∧ (45 : ℕ) • w = w := by revert w; decide +kernel
  simp only [pure_pow, hv, hw, and_self]

/-- An eigenvector is shared by fewer than `165` elements of the index group. -/
theorem card_S (u) (hu : u ≠ 0) :
    Nat.card (S (p := 5) (q := 11) (by norm_num) (by norm_num) u hu) < 3 * 5 * 11 :=
  (card_S_le _ _ hu (fun v w h => ⟨(pow_split v w).1 ▸ Subgroup.pow_mem _ h 66,
    (pow_split v w).2 ▸ Subgroup.pow_mem _ h 45⟩) aniso5 aniso11).trans_lt (by norm_num)

end

section

/-- The index type of the matrices. -/
abbrev I := ZMod 5 × ZMod 11 × ZMod 3

/-- The dimension is `165`. -/
theorem card_I : Fintype.card I = 165 := by simp [ZMod.card]

/-- The index group has order `165 ^ 2`. -/
theorem card_G : Fintype.card (G 5 11) = Fintype.card I ^ 2 := by
  rw [card_I, Fintype.card_prod, card_H, card_H]
  norm_num

/-- No change of bases puts all first columns (indeed, any fixed column) of the basis into
monomial form. -/
theorem not_monomial (P Q : Matrix I I ℂ) (hP : IsUnit P) (hQ : IsUnit Q) (j : I) :
    ¬ ∀ g : G 5 11, ∃ i, ∀ k, k ≠ i → (P * D g * Q) k j = 0 :=
  not_monomial_of_card _ _ card_S P Q hP hQ j

end

end NiceErrorBasis

public section

namespace OpenQuantumProblem6

open NiceErrorBasis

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
  let e : I ≃ Fin 165 := Fintype.equivFinOfCardEq card_I
  let F := reindexAlgEquiv ℂ ℂ e
  have hu (g : G 5 11) : (F (D g))ᴴ * F (D g) = 1 := by
    change F (D g)ᴴ * F (D g) = 1
    rw [← map_mul, D_unitary (by norm_num) (by norm_num), map_one]
  have hmul (g h : G 5 11) : Ph (F (D g) * F (D h)) (F (D (g * h))) := by
    obtain ⟨c, hc, he⟩ := D_mul (by norm_num) (by norm_num) g h
    exact ⟨c, hc, by rw [← map_mul, he, map_smul]⟩
  refine ⟨165, by norm_num, G 5 11, inferInstance, inferInstance, inferInstance,
    fun g => ⟨F (D g), mem_unitaryGroup_iff'.2 (hu g)⟩,
    ⟨⟨by rw [card_G, card_I], fun g h => ?_⟩, by simp only [D_one, map_one], hmul⟩, ?_⟩
  · change ((F (D g))ᴴ * F (D h)).trace = _
    split_ifs with hgh
    · simp [← hgh, hu]
    · obtain ⟨c, hc, he⟩ := hmul g (g⁻¹ * h)
      rw [mul_inv_cancel_left] at he
      have ht : (F (D (g⁻¹ * h))).trace = 0 :=
        (Equiv.sum_comp e.symm fun i => D (g⁻¹ * h) i i).trans
          (trace_D _ fun h' => hgh (inv_mul_eq_one.1 h'))
      rw [← inv_smul_smul₀ (phase_ne hc) (F (D h)), ← he, Matrix.mul_smul, ← Matrix.mul_assoc,
        hu, Matrix.one_mul, trace_smul, ht, smul_zero]
  · rintro ⟨V, hV⟩
    refine not_monomial (F.symm V.1) (F.symm V.1ᴴ)
      (.map F.symm (.of_mul_eq_one _ (mem_unitaryGroup_iff.1 V.2)))
      (.map F.symm (.of_mul_eq_one _ (mem_unitaryGroup_iff'.1 V.2))) (e.symm 0) fun g => ?_
    obtain ⟨σ, c, -, h⟩ := hV g
    refine ⟨e.symm (σ.symm 0), fun k hk => ?_⟩
    have hF : F.symm V.1 * D g * F.symm V.1ᴴ = F.symm (V.1 * F (D g) * V.1ᴴ) := by
      simp only [map_mul, AlgEquiv.symm_apply_apply]
    rw [hF]
    refine (h (e k) (e (e.symm 0))).trans (ite_eq_right fun h0 => hk ?_)
    rw [e.apply_symm_apply] at h0
    rw [h0, σ.symm_apply_apply, e.symm_apply_apply]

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
  intro h
  obtain ⟨d, hd, G, _, _, _, U, hU, hm⟩ := exists_non_monomial_nice_error_basis
  exact hm (isMonomialBasis_of_isNiceErrorBasis_of_isShiftAndMultiplyBasis hU (h d hd G U hU))

end OpenQuantumProblem6
