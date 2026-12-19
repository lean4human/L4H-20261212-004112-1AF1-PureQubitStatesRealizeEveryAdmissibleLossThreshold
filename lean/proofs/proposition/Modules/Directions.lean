import Ensemble

namespace Loss
open Finset Matrix PureQubitLoss
open scoped MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

open Function

def same (u v : Spin) := ∀ c d, u c * v d = u d * v c
def overlap (u v : Spin) := ∑ i, u i * star (v i)

theorem spin_ne {u : Spin} (h : overlap u u = 1) : u ≠ 0 := by
  rintro rfl
  simp [overlap] at h

theorem same_refl (u : Spin) : same u u := fun _ _ => mul_comm _ _

theorem same_sym {u v : Spin} (h : same u v) : same v u := by
  intro i j
  rw [mul_comm, h, mul_comm]

theorem same_trans {u v w : Spin} (hv : v ≠ 0) (h : same u v) (k : same v w) :
    same u w := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hv
  intro i j
  apply mul_right_cancel₀ (show v b ≠ 0 from hb)
  linear_combination w j * h i b - w i * h j b + u b * k i j

variable {V G : Type} [DecidableEq V]
abbrev Wave (V : Type) := (V → Bit) → ℂ

def line (f : Wave V) (t : V) (u : Spin) : Prop :=
  ∀ (x : V → Bit) (i j : Bit), f (update x t i) * u j = f (update x t j) * u i

theorem line_same {f : Wave V} {t : V} {u v : Spin} (h : line f t u)
    (hu : u ≠ 0) (hs : same u v) : line f t v :=
  fun x => same_trans hu (u := fun i => f (update x t i)) (h x) hs

theorem line_atom [Fintype V] (c : ℂ) (w : V → Spin) (t : V) :
    line (atom c w) t (w t) := by
  intro x i j
  have he (b) : atom c w (update x t b) =
      c * (w t b * ∏ s ∈ univ.erase t, w s (x s)) := by
    unfold atom
    rw [← mul_prod_erase _ _ (mem_univ t), update_self]
    congr 2
    apply prod_congr rfl
    intro s hs
    rw [update_of_ne (mem_erase.mp hs).1]
  rw [he, he]
  ring

theorem line_update {f : Wave V} {t s : V} {u : Spin} (h : line f t u)
    (hneq : t ≠ s) (b : Bit) : line (fun x => f (update x s b)) t u := by
  intro x i j
  dsimp only
  rw [update_comm hneq, update_comm hneq]
  exact h _ i j

theorem line_sum {K : Type} (S : Finset K) (f : K → Wave V) {t : V} {u : Spin}
    (h : ∀ k ∈ S, line (f k) t u) :
    line (fun x => ∑ k ∈ S, f k x) t u := by
  intro x i j
  rw [sum_mul, sum_mul]
  exact sum_congr rfl fun k hk => h k hk _ _ _

theorem line_scale {f : Wave V} {t : V} {u : Spin} (h : line f t u)
    (a : ℂ) : line (fun x => a * f x) t u := by
  intro x i j
  rw [mul_assoc, h, mul_assoc]

theorem line_sub {f g : Wave V} {t : V} {u : Spin} (h : line f t u)
    (h' : line g t u) : line (fun x => f x - g x) t u := by
  intro x i j
  rw [sub_mul, sub_mul, h, h']

def contract (f : Wave V) (t : V) (u : Spin) (i j : Bit) : Wave V :=
  fun x => f (update x t i) * u j - f (update x t j) * u i

theorem line_contract {f : Wave V} {t s : V} {u : Spin} (h : line f t u)
    (hneq : t ≠ s) (v : Spin) (i j : Bit) : line (contract f s v i j) t u := by
  unfold contract
  simp_rw [mul_comm _ (v j), mul_comm _ (v i)]
  exact line_sub (line_scale (line_update h hneq i) _) (line_scale (line_update h hneq j) _)

theorem line_unique {f : Wave V} {t : V} {u v : Spin} (h : line f t u)
    (k : line f t v) (hn : ¬same u v) : ∀ x, f x = 0 := by
  intro x
  by_contra hf
  have he : (fun i => f (update x t i)) ≠ 0 := by
    intro hz
    exact hf (by simpa using congrFun hz (x t))
  exact hn (same_trans he (same_sym (h x)) (k x))

def markers (T : Finset V) (w : G → V → Spin) :=
  ∀ s ∈ T, ∀ g h, g ≠ h → ¬ same (w g s) (w h s)

/-- Linear independence of groups with distinguishable directions at every marker. -/
theorem independent_groups (w : G → V → Spin) (A : Finset G) (T : Finset V)
    (hm : markers T w) (hc : A.card ≤ T.card + 1) (f : G → Wave V)
    (hf : ∀ g ∈ A, ∀ t ∈ T, line (f g) t (w g t))
    (he : ∀ x, ∑ g ∈ A, f g x = 0) : ∀ g ∈ A, ∀ x, f g x = 0 := by
  classical
  induction A using Finset.strongInductionOn generalizing T f with
  | _ A ih =>
    intro g hg
    by_cases hs : A = {g}
    · simpa [hs] using he
    obtain ⟨h,hh,hng⟩ : ∃ h ∈ A, h ≠ g := by
      by_contra! hn
      exact hs (Subset.antisymm (fun i hi => mem_singleton.mpr (hn i hi))
        (singleton_subset_iff.mpr hg))
    have hc' : 1 < A.card := one_lt_card.mpr ⟨h,hh,g,hg,hng⟩
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < T.card by omega)
    apply line_unique (hf g hg t ht) _ (hm t ht g h (Ne.symm hng))
    intro x i j
    let q := fun a => contract (f a) t (w h t) i j
    have hq : ∀ y, ∑ a ∈ A.erase h, q a y = 0 := by
      intro y
      have ht0 : q h y = 0 := sub_eq_zero.mpr (hf h hh t ht y i j)
      conv_lhs => rw [← add_zero (∑ a ∈ A.erase h, q a y), ← ht0, sum_erase_add _ _ hh]
      simp only [q, contract, sum_sub_distrib, ← sum_mul, he, zero_mul, sub_self]
    have hl : ∀ a ∈ A.erase h, ∀ s ∈ T.erase t, line (q a) s (w a s) := by
      intro a ha s hst
      exact line_contract (hf a (mem_of_mem_erase ha) s (mem_of_mem_erase hst))
        (mem_erase.mp hst).1 _ _ _
    have hi := ih (A.erase h) (erase_ssubset hh) (T.erase t)
      (fun s hs => hm s (mem_of_mem_erase hs)) (by
        rw [card_erase_of_mem hh, card_erase_of_mem ht]
        omega) q hl hq g (mem_erase.mpr ⟨Ne.symm hng,hg⟩) x
    exact sub_eq_zero.mp hi

end
end Loss
