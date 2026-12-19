import Classify

namespace Loss
open Finset Matrix PureQubitLoss
open scoped MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {V G I K : Type} [DecidableEq V] [Fintype G] [DecidableEq G] [Fintype I] [Fintype K]

def component (l : K → G) (p : K → Wave V) (k : K) (g : G) : Wave V :=
  fun x => if l k = g then p k x else 0

def cross (d : I → G → Wave V) (g h : G) (x y : V → Bit) :=
  ∑ i, d i g x * star (d i h y)

omit [DecidableEq G] in
theorem split_mix (w : G → V → Spin) (T : Finset V) (hm : markers T w)
    (hc : Fintype.card G ≤ T.card) (f : I → Wave V) (p : K → Wave V)
    (h : ∀ x y, mix f x y = mix p x y)
    (d : I → G → Wave V) (e : K → G → Wave V)
    (hd : ∀ i g, belongs w T g (d i g)) (he : ∀ k g, belongs w T g (e k g))
    (hf : ∀ i x, f i x = ∑ g, d i g x) (hp : ∀ k x, p k x = ∑ g, e k g x)
    (g j : G) (x y : V → Bit) : cross d g j x y = cross e g j x y := by
  have hs (z : V → Bit) :
      ∑ i, d i g x * star (f i z) = ∑ k, e k g x * star (p k z) := by
    apply unique_sum w T hm hc
      (fun a r => ∑ i, d i a r * star (f i z))
      (fun a r => ∑ k, e k a r * star (p k z)) _ _ _ g x
    · intro a t ht
      apply line_sum univ (fun i r => d i a r * star (f i z))
      intro i _
      simp_rw [mul_comm _ (star (f i z))]
      exact line_scale (hd i a t ht) _
    · intro a t ht
      apply line_sum univ (fun k r => e k a r * star (p k z))
      intro k _
      simp_rw [mul_comm _ (star (p k z))]
      exact line_scale (he k a t ht) _
    · intro r
      conv_lhs => rw [sum_comm]
      conv_rhs => rw [sum_comm]
      simp_rw [← sum_mul, ← hf, ← hp]
      exact h r z
  apply star_injective
  simp only [cross, star_sum, star_mul, star_star]
  apply unique_sum w T hm hc
    (fun a z => ∑ i, d i a z * star (d i g x))
    (fun a z => ∑ k, e k a z * star (e k g x)) _ _ _ j y
  · intro a t ht
    apply line_sum univ (fun i z => d i a z * star (d i g x))
    intro i _
    simp_rw [mul_comm _ (star (d i g x))]
    exact line_scale (hd i a t ht) _
  · intro a t ht
    apply line_sum univ (fun k z => e k a z * star (e k g x))
    intro k _
    simp_rw [mul_comm _ (star (e k g x))]
    exact line_scale (he k a t ht) _
  · intro z
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    simp_rw [← sum_mul, ← hf, ← hp]
    simpa only [star_sum, star_mul, star_star] using congrArg star (hs z)

theorem blocks [Fintype V] [Nonempty G] (w : G → V → Spin) (T : Finset V)
    (hm : markers T w) (hc : Fintype.card G ≤ T.card)
    (f : I → Wave V) (p : K → Wave V) (h : ∀ x y, mix f x y = mix p x y)
    (hp : ∀ k, ∀ t ∈ T, ∃ u : Spin, u ≠ 0 ∧ line (p k) t u)
    (d : I → G → Wave V) (hd : ∀ i g, belongs w T g (d i g))
    (hf : ∀ i x, f i x = ∑ g, d i g x) :
    ∃ l : K → G, ∀ g j x y, cross d g j x y =
      if g = j then ∑ k ∈ univ.filter (fun k => l k = g), p k x * star (p k y) else 0 := by
  obtain ⟨l,hl⟩ := assign w T hm hc f p h hp d hd hf
  have he (k g) : belongs w T g (component l p k g) := by
    by_cases hkg : l k = g
    · subst g
      have he : component l p k (l k) = p k := by funext x; simp [component]
      rw [he]
      exact hl k
    · intro t _ x i j
      simp [component,hkg]
  have hpe (k x) : p k x = ∑ g, component l p k g x := by simp [component]
  refine ⟨l, fun g j x y => ?_⟩
  rw [split_mix w T hm hc f p h d (component l p) hd he hf hpe]
  unfold cross
  by_cases hj : g = j
  · subst j
    rw [ite_eq_left (Eq.refl g), sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases hkg : l k = g <;> simp [component,hkg]
  · rw [ite_eq_right hj]
    apply sum_eq_zero
    intro k _
    by_cases hkg : l k = g
    · simp [component,hkg,hj]
    · simp [component,hkg]

end
end Loss
