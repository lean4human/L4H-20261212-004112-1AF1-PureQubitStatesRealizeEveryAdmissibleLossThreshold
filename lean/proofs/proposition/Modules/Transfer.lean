import Sites

namespace Loss
open Finset Matrix PureQubitLoss
open scoped MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

open Function
variable {V G : Type} [DecidableEq V] [Fintype G]

def takeOut (f : Wave V) (s : V) (u : Spin) : Wave V :=
  fun x => ∑ j, star (u j) * f (update x s j)

theorem take_eq {f : Wave V} {s : V} {u : Spin} (h : line f s u)
    (hu : overlap u u = 1) (x : V → Bit) (i : Bit) :
    f (update x s i) = u i * takeOut f s u x := by
  calc
    _ = f (update x s i) * ∑ j, u j * star (u j) := by rw [show ∑ j, u j * star (u j) = 1 from hu, mul_one]
    _ = _ := by
      unfold takeOut
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [← mul_assoc, h x i j]
      ring

theorem take_line {f : Wave V} {s t : V} {u : Spin} (h : line f t u)
    (hne : t ≠ s) (v : Spin) : line (takeOut f s v) t u :=
  line_sum univ (fun j x => star (v j) * f (update x s j))
    fun j _ => line_scale (line_update h hne j) _

theorem pair_eq (f : Wave V) (a b : V) (hab : a ≠ b) (A B : Spin)
    (ha : line f a A) (hb : line f b B) (hna : overlap A A = 1) (hnb : overlap B B = 1)
    (x : V → Bit) (i j : Bit) :
    f (update (update x a i) b j) =
      A i * B j * takeOut (takeOut f b B) a A x := by
  rw [take_eq hb hnb, take_eq (take_line ha hab B) hna]
  ring

theorem transfer [Fintype V] [Nonempty G] (ψ : Wave V)
    (a b : V) (hab : a ≠ b) (T : Finset V) (ht : ∀ t ∈ T, t ∉ ({a,b} : Finset V))
    (w : G → V → Spin) (hm : markers T w) (hc : Fintype.card G ≤ T.card)
    (hn : ∀ g t, t ∈ insert a (insert b T) → overlap (w g t) (w g t) = 1)
    (ho : ∀ g h, overlap (w g b) (w h b) = 0 → overlap (w g a) (w h a) = 0)
    (f : G → Wave V) (hf : ∀ g, belongs w (insert a (insert b T)) g (f g))
    (hs : ∀ x, ψ x = ∑ g, f g x) (sep : IsFullySeparableLocal (reduced {a,b} ψ)) :
    IsFullySeparableLocal (reduced {a} ψ) := by
  classical
  let A := fun g => w g a
  let B := fun g => w g b
  let F := fun g => takeOut (takeOut (f g) b (B g)) a (A g)
  have hB (g) : overlap (B g) (B g) = 1 := hn g b (by simp)
  have ee (g x i j) : f g (update (update x a i) b j) = A g i * B g j * F g x :=
    pair_eq _ _ _ hab _ _ (hf g a (by simp)) (hf g b (by simp)) (hn g a (by simp)) (hB g) _ _ _
  have he (z x) : pairSlice a b ψ z x = ∑ g, pairTerm A B F z g x := by
    unfold pairSlice
    rw [hs]
    exact sum_congr rfl fun g _ => ee g x _ _
  have hs' : (fun i x => ψ (update x a i)) =
      (fun i x => ∑ g, oneTerm A B F b i g x) := by
    funext i x
    rw [hs]
    apply sum_congr rfl
    intro g _
    have ht' := ee g x i (x b)
    rw [update_comm hab, update_eq_self] at ht'
    exact ht'
  have hd (z g) : belongs w T g (pairTerm A B F z g) := by
    intro t ht'
    have ht'' := ht t ht'
    simp only [mem_insert, mem_singleton, not_or] at ht''
    exact line_scale (take_line (take_line (hf g t (by simp [ht'])) ht''.2 (B g))
      ht''.1 (A g)) _
  obtain ⟨K,iK,c,u,hu,hc',hρ⟩ := sep_ensemble sep
  let p := fun k (x : V → Bit) => atom (c k) (u k) (restrictAt {a,b} x)
  have hp (k t) (hst : t ∈ T) : ∃ v : Spin, v ≠ 0 ∧ line (p k) t v := by
    let i : LeftAt ({a,b} : Finset V) := ⟨t, ht t hst⟩
    exact ⟨u k i, spin_ne (hu k i), raised_line _ _ _ (ht t hst) _ (line_atom _ _ _)⟩
  have hm' (x y) : mix (pairSlice a b ψ) x y = mix p x y :=
    (two_eq a b hab ψ x y).symm.trans (hρ _ _)
  obtain ⟨l,hl⟩ := blocks w T hm hc _ p hm' hp _ hd he
  apply rebuild a b hab ψ c u (fun k => B (l k)) hu (fun k => hB _) hc'
  intro x y
  rw [hs']
  exact restore A B F b hB ho p l hl x y

end
end Loss
