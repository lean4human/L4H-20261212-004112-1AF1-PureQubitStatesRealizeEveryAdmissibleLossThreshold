import Transfer

namespace Loss
open Finset Matrix PureQubitLoss
open scoped MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]

def patternAt (w : I → V → Spin) (s : V) (i j : I) : Bool × Bool := by
  classical
  exact (decide (same (w i s) (w j s)), decide (overlap (w i s) (w j s) = 0))

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem pattern_same {w : I → V → Spin} {s t : V} (h : patternAt w s = patternAt w t)
    (i j) : same (w i s) (w j s) ↔ same (w i t) (w j t) := by
  have he := congrArg Prod.fst (congrFun (congrFun h i) j)
  simpa [patternAt] using congrArg (fun b : Bool => b = true) he

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem pattern_orth {w : I → V → Spin} {s t : V} (h : patternAt w s = patternAt w t)
    (i j) : overlap (w i s) (w j s) = 0 ↔ overlap (w i t) (w j t) = 0 := by
  have he := congrArg Prod.snd (congrFun (congrFun h i) j)
  simpa [patternAt] using congrArg (fun b : Bool => b = true) he

theorem many (w : I → V → Spin) (D : Finset V) (hd : D.card = 2)
    (hi : Fintype.card I ≤ 4) (hv : 6 * 2^32 + 2 < Fintype.card V) :
    ∃ (a b : V) (T : Finset V), a ≠ b ∧ 4 ≤ T.card ∧
      (∀ t ∈ T, t ∉ ({a,b} : Finset V)) ∧
      ∀ t ∈ insert a (insert b T), t ∉ D ∧ patternAt w t = patternAt w a := by
  classical
  have hc : Fintype.card (I → I → Bool × Bool) ≤ 2 ^ 32 := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, ← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2 * 2) (Nat.mul_le_mul hi hi)).trans (by decide)
  have hlt : (univ : Finset (I → I → Bool × Bool)).card * 6 < (univ \ D).card := by
    rw [card_univ, card_sdiff_of_subset (subset_univ _), hd, card_univ]
    omega
  obtain ⟨p,_,hp⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := patternAt w) (fun _ _ => mem_univ _) hlt
  let S := (univ \ D).filter fun t => patternAt w t = p
  change 6 < S.card at hp
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < S.card by omega)
  refine ⟨a,b,(S.erase a).erase b,hab,?_,?_,?_⟩
  · rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hab,hb⟩), card_erase_of_mem ha]
    omega
  · intro t ht
    simp only [mem_erase] at ht
    simp [ht.1,ht.2.1]
  intro t ht
  have hs : t ∈ S := by
    simp only [mem_insert, mem_erase] at ht
    rcases ht with rfl|rfl|h
    · exact ha
    · exact hb
    · exact h.2.2
  exact ⟨(mem_sdiff.mp (mem_filter.mp hs).1).2,
    (mem_filter.mp hs).2.trans (mem_filter.mp ha).2.symm⟩

theorem merged [Nonempty I] (w : I → V → Spin) (D : Finset V) (hd : D.card = 2)
    (hi : Fintype.card I ≤ 4) (hv : 6 * 2^32 + 2 < Fintype.card V)
    (ψ : Wave V) (f : I → Wave V) (hs : ∀ x, ψ x = ∑ i, f i x)
    (ht : ∀ i t, t ∉ D → overlap (w i t) (w i t) = 1 ∧ line (f i) t (w i t))
    (hp : ∀ J : Finset V, J.card = 2 → IsFullySeparableLocal (reduced J ψ)) :
    ∃ a : V, IsFullySeparableLocal (reduced {a} ψ) := by
  classical
  obtain ⟨a,b,T,hab,hT,hout,hr⟩ := many w D hd hi hv
  let r : I → I → Bool := fun i j => decide (same (w i a) (w j a))
  let G := Set.range r
  let l : I → G := fun i => ⟨r i,i,rfl⟩
  let rep : G → I := fun g => g.property.choose
  have he (g : G) : r (rep g) = g.val := g.property.choose_spec
  have hunit (i) : w i a ≠ 0 := spin_ne (ht i a (hr a (by simp)).1).1
  have heq (i j) : r i = r j ↔ same (w i a) (w j a) := by
    constructor
    · intro hh
      have hj : r j j = true := by simp [r,same_refl]
      rw [← hh] at hj
      simpa [r] using hj
    intro hh
    funext k
    have hk : same (w i a) (w k a) ↔ same (w j a) (w k a) :=
      ⟨same_trans (hunit i) (same_sym hh),same_trans (hunit j) hh⟩
    simp [r,hk]
  let W := fun g => w (rep g)
  let F := fun (g : G) (x : V → Bit) => ∑ i ∈ univ.filter (fun i => l i = g), f i x
  have hG : Fintype.card G ≤ T.card := (Fintype.card_range_le r).trans (hi.trans hT)
  let _ : Nonempty G := ⟨l (Classical.arbitrary I)⟩
  refine ⟨a, transfer ψ a b hab T hout W ?_ hG ?_ ?_ F ?_ ?_ (hp _ ?_)⟩
  · intro t h g k hne hs'
    have ht' := (hr t (by simp [h])).2
    have hh := (heq _ _).mpr ((pattern_same ht' (rep g) (rep k)).mp hs')
    rw [he,he] at hh
    exact hne (Subtype.ext hh)
  · exact fun g t h => (ht (rep g) t (hr t h).1).1
  · exact fun g k => (pattern_orth (hr b (by simp)).2 (rep g) (rep k)).mp
  · intro g t h
    apply line_sum _ f
    intro i hmem
    have hh : r i = r (rep g) := (congrArg Subtype.val (mem_filter.mp hmem).2).trans (he g).symm
    have hn := ht i t (hr t h).1
    exact line_same hn.2 (spin_ne hn.1) ((pattern_same (hr t h).2 i (rep g)).mpr ((heq _ _).mp hh))
  · intro x
    exact (hs x).trans (sum_fiberwise univ l (fun i => f i x)).symm
  · simp [hab]

end
end Loss
