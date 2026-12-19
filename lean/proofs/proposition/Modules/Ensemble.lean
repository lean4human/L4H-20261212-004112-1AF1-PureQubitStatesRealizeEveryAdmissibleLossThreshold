import Support

namespace Loss
open Finset Matrix PureQubitLoss
open scoped MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

open scoped BigOperators
abbrev Spin := Bit → ℂ
def size (u : Spin) := ∑ i, Complex.normSq (u i)
def ketNorm (u : Spin) := Real.sqrt (size u)
def unitSpin (u : Spin) : Spin :=
  if u = 0 then fun i => if i = 0 then 1 else 0 else fun i => u i / (ketNorm u : ℂ)

theorem normEq (u : Spin) : (ketNorm u : ℂ) * star (ketNorm u : ℂ) = ∑ i, u i * star (u i) := by
  have h : 0 ≤ size u := sum_nonneg fun _ _ => Complex.normSq_nonneg _
  change _ = ∑ i, u i * starRingEnd ℂ (u i)
  simp_rw [Complex.mul_conj]
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← sq]
  exact congrArg Complex.ofReal (Real.sq_sqrt h)

theorem norm_ne {u : Spin} (h : u ≠ 0) : (ketNorm u : ℂ) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hp : 0 < size u := sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i, mem_univ _, Complex.normSq_pos.mpr hi⟩
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'

theorem unitEq (u : Spin) : ∑ i, unitSpin u i * star (unitSpin u i) = 1 := by
  by_cases h : u = 0
  · simp [unitSpin, h]
  simp only [unitSpin, ite_eq_right h, star_div₀, div_mul_div_comm, ← sum_div, ← normEq]
  exact div_self (mul_ne_zero (norm_ne h) (star_ne_zero.mpr (norm_ne h)))

theorem split_unit (u : Spin) (i) : (ketNorm u : ℂ) * unitSpin u i = u i := by
  by_cases h : u = 0
  · simp [h, ketNorm, size]
  simp only [unitSpin, ite_eq_right h, mul_div_cancel₀ _ (norm_ne h)]

variable {V : Type} [Fintype V] [DecidableEq V]
def atom (c : ℂ) (u : V → Spin) (x : V → Bit) : ℂ := c * ∏ i, u i (x i)

def ensemble (ρ : Matrix (V → Bit) (V → Bit) ℂ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (c : K → ℂ) (u : K → V → Spin),
    (∀ k i, ∑ b, u k i b * star (u k i b) = 1) ∧
    (∑ k, Complex.normSq (c k)) = 1 ∧
    ∀ x y, ρ x y = mix (fun k => atom (c k) (u k)) x y

theorem atom_mass (c : ℂ) (u : V → Spin) (hu : ∀ i, ∑ b, u i b * star (u i b) = 1) :
    (∑ x, atom c u x * star (atom c u x)) = (Complex.normSq c : ℂ) := by
  calc
    _ = (c * star c) * ∑ x : V → Bit, ∏ i, u i (x i) * star (u i (x i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [prod_mul_distrib, atom, star_mul, star_prod]
      ring
    _ = _ := by
      rw [← Fintype.prod_sum (fun i b => u i b * star (u i b))]
      simp_rw [hu, prod_const_one, mul_one]
      exact Complex.mul_conj _

theorem ensemble_sep {ρ : Matrix (V → Bit) (V → Bit) ℂ} (h : ensemble ρ) :
    IsFullySeparableLocal ρ := by
  obtain ⟨K, iK, c, u, hu, hc, he⟩ := h
  choose σ hσ using fun k i => pure_local (u k i) (hu k i)
  let e := (Fintype.equivFin K).symm
  refine ⟨_, fun j => Complex.normSq (c (e j)), fun j => σ (e j),
    fun _ => Complex.normSq_nonneg _, (e.sum_comp _).trans hc, ?_⟩
  intro x y
  rw [he, mix, ← e.sum_comp]
  apply sum_congr rfl
  intro j _
  simp_rw [hσ, atom, star_mul, star_prod, prod_mul_distrib, ← Complex.mul_conj]
  simp only [Complex.star_def]
  ring

theorem sep_ensemble {ρ : Matrix (V → Bit) (V → Bit) ℂ} (h : IsFullySeparableLocal ρ) :
    ensemble ρ := by
  obtain ⟨k,p,σ,hp,ht,he⟩ := h
  let A := Fin k × (V → Bit)
  let raw (a : A) (i : V) := root (σ a.1 i) (a.2 i)
  let c (a : A) : ℂ := (Real.sqrt (p a.1) : ℂ) * ∏ i, (ketNorm (raw a i) : ℂ)
  let u (a : A) (i : V) := unitSpin (raw a i)
  have hu (a i) : ∑ b, u a i b * star (u a i b) = 1 := unitEq _
  have hat (a : A) (x : V → Bit) :
      atom (c a) (u a) x = (Real.sqrt (p a.1) : ℂ) * ∏ i, raw a i (x i) := by
    simp only [atom, c, u, mul_assoc, ← prod_mul_distrib, split_unit]
  have hρ (x y) : ρ x y = mix (fun a => atom (c a) (u a)) x y := by
    rw [he, mix, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    simp_rw [root_eq]
    rw [Fintype.prod_sum (fun i z => root (σ j i) z (x i) * star (root (σ j i) z (y i))), mul_sum]
    apply sum_congr rfl
    intro z _
    rw [hat, hat, star_mul, star_prod, prod_mul_distrib]
    have hs : (p j : ℂ) = (Real.sqrt (p j) : ℂ) * star (Real.sqrt (p j) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (hp j)]
    change (p j : ℂ) * _ = (↑(Real.sqrt (p j)) * ∏ i, root (σ j i) (z i) (x i)) *
      ((∏ i, star (root (σ j i) (z i) (y i))) * star ↑(Real.sqrt (p j)))
    conv_lhs => rw [hs]
    ring
  refine ⟨A, inferInstance, c, u, hu, ?_, hρ⟩
  have htr (j i) : ∑ b, (σ j i).val b b = 1 := (σ j i).property.2
  have hρtr : ∑ x, ρ x x = 1 := by
    simp_rw [he]
    rw [sum_comm]
    conv_rhs => rw [← Complex.ofReal_one, ← ht, Complex.ofReal_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum, ← Fintype.prod_sum (fun i b => (σ j i).val b b)]
    simp_rw [htr, prod_const_one, mul_one]
  simp_rw [hρ, mix] at hρtr
  rw [sum_comm] at hρtr
  simp_rw [atom_mass _ _ (hu _), ← Complex.ofReal_sum] at hρtr
  exact_mod_cast hρtr

end
end Loss
