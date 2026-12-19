import Directions

namespace Loss
open Finset Matrix PureQubitLoss
open scoped MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

open Function
variable {V G : Type} [DecidableEq V] [Fintype G]

def belongs (w : G → V → Spin) (T : Finset V) (g : G) (f : Wave V) :=
  ∀ t ∈ T, line f t (w g t)

theorem classify [Nonempty G] (w : G → V → Spin) (T : Finset V)
    (hm : markers T w) (hc : Fintype.card G ≤ T.card)
    (p : Wave V) (f : G → Wave V) (hf : ∀ g, belongs w T g (f g))
    (he : ∀ x, p x = ∑ g, f g x)
    (hp : ∀ t ∈ T, ∃ u : Spin, u ≠ 0 ∧ line p t u) :
    ∃ g, belongs w T g p := by
  classical
  obtain ⟨t, ht⟩ := card_pos.mp (Fintype.card_pos.trans_le hc)
  obtain ⟨u, hu, hpu⟩ := hp t ht
  have hs (g) : line (f g) t u := by
    intro x i j
    let q := fun a => contract (f a) t u i j
    have hq (y) : ∑ a, q a y = 0 := by
      simp only [q, contract, sum_sub_distrib, ← sum_mul, ← he]
      exact sub_eq_zero.mpr (hpu y i j)
    have hl : ∀ a ∈ univ, ∀ s ∈ T.erase t, line (q a) s (w a s) := by
      intro a _ s hst
      exact line_contract (hf a s (mem_of_mem_erase hst)) (mem_erase.mp hst).1 _ _ _
    exact sub_eq_zero.mp (independent_groups w univ (T.erase t)
      (fun s hs => hm s (mem_of_mem_erase hs)) (by
        rw [card_univ, card_erase_of_mem ht]
        omega) q hl hq g (mem_univ _) x)
  by_cases hex : ∃ g, same (w g t) u
  · obtain ⟨g, hg⟩ := hex
    have hg' : p = f g := by
      ext x
      rw [he]
      apply sum_eq_single_of_mem g (mem_univ _)
      intro a _ ha
      exact line_unique (hf a t ht) (hs a)
        (fun h => hm t ht a g ha (same_trans hu h (same_sym hg))) x
    exact ⟨g, hg'.symm ▸ hf g⟩
  · push Not at hex
    have h0 (x) : p x = 0 := by
      rw [he]
      exact sum_eq_zero fun a _ => line_unique (hf a t ht) (hs a) (hex a) x
    exact ⟨Classical.arbitrary G, fun s _ x i j => by simp [h0]⟩

theorem unique_sum (w : G → V → Spin) (T : Finset V) (hm : markers T w)
    (hc : Fintype.card G ≤ T.card)
    (f g : G → Wave V) (hf : ∀ i, belongs w T i (f i)) (hg : ∀ i, belongs w T i (g i))
    (h : ∀ x, ∑ i, f i x = ∑ i, g i x) (i : G) (x : V → Bit) : f i x = g i x := by
  have he (y) : ∑ j, (f j y - g j y) = 0 := by rw [sum_sub_distrib, h, sub_self]
  exact sub_eq_zero.mp (independent_groups w univ T hm (by rw [card_univ]; omega)
    (fun j y => f j y - g j y)
    (fun j _ t ht => line_sub (hf j t ht) (hg j t ht)) he i (mem_univ _) x)

variable {K : Type} [Fintype K]

theorem assign [Nonempty G] {I : Type} [Fintype I]
    (w : G → V → Spin) (T : Finset V) (hm : markers T w) (hc : Fintype.card G ≤ T.card)
    (f : I → Wave V) (p : K → Wave V) (h : ∀ x y, mix f x y = mix p x y)
    (hp : ∀ k, ∀ t ∈ T, ∃ u : Spin, u ≠ 0 ∧ line (p k) t u)
    (d : I → G → Wave V) (hd : ∀ i g, belongs w T g (d i g))
    (he : ∀ i x, f i x = ∑ g, d i g x) [Fintype V] :
    ∃ l : K → G, ∀ k, belongs w T (l k) (p k) := by
  obtain ⟨c,hc'⟩ := expand (mix_span h).symm
  have hpp (k) : ∃ g, belongs w T g (p k) := by
    apply classify w T hm hc (p k) (fun g x => ∑ i, c k i * d i g x) _ _ (hp k)
    · intro g t ht
      exact line_sum univ (fun i x => c k i * d i g x) fun i _ => line_scale (hd i g t ht) _
    · intro x
      rw [hc']
      simp_rw [he, mul_sum]
      rw [sum_comm]
  exact Classical.axiomOfChoice hpp

end
end Loss
