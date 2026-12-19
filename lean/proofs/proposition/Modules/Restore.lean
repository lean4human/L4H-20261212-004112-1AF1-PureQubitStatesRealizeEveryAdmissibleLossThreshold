import Blocks

namespace Loss
open Finset Matrix PureQubitLoss
open scoped MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

open Function
variable {V G K : Type} [Fintype G] [DecidableEq G] [Fintype K]

def pairTerm (A B : G → Spin) (F : G → Wave V) (z : Bit × Bit) (g : G) (x : V → Bit) :=
  A g z.1 * B g z.2 * F g x

def oneTerm (A B : G → Spin) (F : G → Wave V) (b : V) (i : Bit) (g : G) (x : V → Bit) :=
  A g i * B g (x b) * F g x

omit [Fintype G] [DecidableEq G] in
theorem pair_cross (A B : G → Spin) (F : G → Wave V) (g h : G) (x y : V → Bit) :
    cross (pairTerm A B F) g h x y =
      overlap (B g) (B h) * (overlap (A g) (A h) * F g x * star (F h y)) := by
  unfold cross pairTerm overlap
  rw [Fintype.sum_prod_type, ← mul_assoc, mul_comm (∑ i, B g i * star (B h i))]
  simp only [sum_mul, mul_sum, star_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

omit [Fintype G] [DecidableEq G] in
theorem one_cross (A B : G → Spin) (F : G → Wave V) (b : V) (g h : G) (x y : V → Bit) :
    cross (oneTerm A B F b) g h x y =
      (B g (x b) * star (B h (y b))) * (overlap (A g) (A h) * F g x * star (F h y)) := by
  simp only [cross, oneTerm, overlap, sum_mul, mul_sum, star_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem restore (A B : G → Spin) (F : G → Wave V) (b : V)
    (hb : ∀ g, overlap (B g) (B g) = 1)
    (ho : ∀ g h, overlap (B g) (B h) = 0 → overlap (A g) (A h) = 0)
    (p : K → Wave V) (l : K → G)
    (hc : ∀ g h x y, cross (pairTerm A B F) g h x y =
      if g = h then ∑ k ∈ univ.filter (fun k => l k = g), p k x * star (p k y) else 0)
    (x y : V → Bit) :
    mix (fun i z => ∑ g, oneTerm A B F b i g z) x y =
    mix (fun k z => B (l k) (z b) * p k z) x y := by
  have hx (g h) (hne : h ≠ g) : cross (oneTerm A B F b) g h x y = 0 := by
    have he := hc g h x y
    rw [ite_eq_right (Ne.symm hne), pair_cross] at he
    rw [one_cross]
    rcases mul_eq_zero.mp he with hu|hu
    · rw [ho g h hu, zero_mul, zero_mul, mul_zero]
    · rw [hu, mul_zero]
  have hy (g) : cross (oneTerm A B F b) g g x y =
      ∑ k ∈ univ.filter (fun k => l k = g),
        B (l k) (x b) * p k x * star (B (l k) (y b) * p k y) := by
    have he := hc g g x y
    rw [ite_eq_left rfl, pair_cross, hb, one_mul] at he
    rw [one_cross, he, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [(mem_filter.mp hk).2, star_mul]
    ring
  calc
    _ = ∑ g, ∑ h, cross (oneTerm A B F b) g h x y := by
      simp only [mix, cross, star_sum, sum_mul, mul_sum]
      conv_lhs => rw [sum_comm]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro g _
      rw [sum_comm]
    _ = ∑ g, cross (oneTerm A B F b) g g x y := by
      apply sum_congr rfl
      intro g _
      exact sum_eq_single_of_mem g (mem_univ _) (fun h _ => hx g h)
    _ = _ := by
      simp_rw [hy]
      exact sum_fiberwise univ l _

end
end Loss
