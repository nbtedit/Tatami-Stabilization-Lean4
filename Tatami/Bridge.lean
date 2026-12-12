module

public import Tatami.Diagonal
public import Tatami.Separation
public import Mathlib.Order.Interval.Finset.Nat

/-! Count actual monomers of a board with a specified sequence of active
orientations. No assumption on the number of monomers or boundary charges. -/
@[expose] public section

namespace Tatami.Bridge
open Tatami.Diagonal Tatami.Diagonal.Arrow Tatami.Separation Finset
variable {w n : ℕ} (B : Board w n) {t p r u v : ℤ}

def singles : Finset (ℕ × ℕ) :=
  ((Icc 1 w) ×ˢ (Icc 1 n)).filter (fun z => B.arr z.1 z.2 = single)

def paid (f : ℤ → ℤ) : Finset ℤ :=
  (singles B).image fun z =>
    let p := (z.1 : ℤ)+z.2-1
    let q := (z.1 : ℤ)-z.2
    q - (q-f p)%2

def Clear (p t : ℤ) : Prop :=
  ∀ x y, Inside w n x y → (x:ℤ)+y=p+1 →
    t ≤ (x:ℤ)-y → (x:ℤ)-y ≤ t+1 → B.arr x y ≠ single

lemma clear_of_unpaid {f : ℤ → ℤ} (h : t ∉ paid B f) (a : t%2 = f p%2) :
    Clear B p t := by
  intro x y hi hs hq hq' he
  apply h
  refine mem_image.mpr ⟨(x,y), ?_, ?_⟩
  · simpa [singles, Inside, he, and_assoc] using hi
  · dsimp
    rw [show (x:ℤ)+y-1=p by omega]
    omega

lemma switch_parity (h : t%2 = r%2) (a : Active B p r) : Active B p t := by
  unfold Active at *
  rw [show (p+t)%2 = (p+r)%2 by omega]
  exact a

lemma first (ht : -(n:ℤ) ≤ t) (hw : t < (w:ℤ)) (pos : 0 < n) (pos' : 0 < w)
    (hp : p = birth t) (a : Active B (p-1) t) (b : Active B p t)
    (clear : Clear B p t) :
    p < death n w t ∧ (TrackBit B p t ↔ 0 ≤ t) := by
  unfold birth at hp
  let x := ((p+t+2)/2).toNat
  let y := ((p-t+1)/2).toNat
  have hi : Inside w n x y := by unfold Inside x y; omega
  have hs : (x:ℤ)+y = p+1 := by unfold x y; omega
  have e := clear x y hi hs (by unfold x y; omega) (by unfold x y; omega)
  unfold TrackBit
  unfold Active at a b
  unfold death
  by_cases h : 0 ≤ t
  · have ey : y = 1 := by unfold y; omega
    have ex : (x:ℤ) = t+1 := by unfold x; omega
    simp only [show (p+t)%2=1 by omega, show (p-1+t)%2=0 by omega,
      ite_true, Int.zero_ne_one, ite_false] at a b ⊢
    have right : B.arr x y = east := by
      cases c : B.arr x y
      · rfl
      · exact (b x y hi hs c).elim
      · obtain ⟨_,d⟩ := B.left x y hi c
        exact (a (x-1) y (by unfold Inside at *; omega) (by omega) d).elim
      · have := (B.down x y hi c).1
        omega
      · contradiction
    have := (B.right x y hi right).1
    exact ⟨by omega, iff_of_true right h⟩
  · have ex : x = 1 := by unfold x; omega
    have ey : (y:ℤ) = -t := by unfold y; omega
    simp only [show (p+t)%2=0 by omega, show (p-1+t)%2=1 by omega,
      ite_true, Int.zero_ne_one, ite_false] at a b ⊢
    have up : B.arr x y = north := by
      cases c : B.arr x y
      · exact (b x y hi hs c).elim
      · rfl
      · have := (B.left x y hi c).1
        omega
      · obtain ⟨_,d⟩ := B.down x y hi c
        exact (a x (y-1) (by unfold Inside at *; omega) (by omega) d).elim
      · contradiction
    have := (B.up x y hi up).1
    exact ⟨by omega, iff_of_false (fun g => g up) h⟩

lemma last (ht : -(n:ℤ) ≤ t) (hw : t < (w:ℤ)) (pos : 0 < n) (pos' : 0 < w)
    (hp : p = death n w t) (a : Active B (p-1) t) (b : Active B p t)
    (clear : Clear B p t) :
    birth t < p ∧ (TrackBit B (p-1) t ↔ t < (w:ℤ)-n) := by
  unfold death at hp
  unfold TrackBit
  unfold Active at a b
  unfold birth
  by_cases h : t < (w:ℤ)-n
  · let x := (n+t+1 : ℤ).toNat
    have hi : Inside w n x n := by unfold Inside x; omega
    have hs : (x:ℤ)+n = p+1 := by unfold x; omega
    have e := clear x n hi hs (by omega) (by omega)
    simp only [show (p+t)%2=0 by omega, show (p-1+t)%2=1 by omega,
      ite_true, Int.zero_ne_one, ite_false] at a b ⊢
    have left : B.arr x n = west := by
      cases c : B.arr x n
      · exact (b x n hi hs c).elim
      · have := (B.up x n hi c).1
        omega
      · rfl
      · obtain ⟨_,d⟩ := B.down x n hi c
        exact (a x (n-1) (by unfold Inside at *; omega) (by omega) d).elim
      · contradiction
    obtain ⟨_,d⟩ := B.left x n hi left
    rw [show ((p-1+t+2)/2).toNat=x-1 by omega,
        show ((p-1-t+1)/2).toNat=n by omega]
    exact ⟨by omega, iff_of_true d h⟩
  · let y := (w-t : ℤ).toNat
    have hi : Inside w n w y := by unfold Inside y; omega
    have hs : (w:ℤ)+y = p+1 := by unfold y; omega
    have e := clear w y hi hs (by omega) (by omega)
    simp only [show (p+t)%2=1 by omega, show (p-1+t)%2=0 by omega,
      ite_true, Int.zero_ne_one, ite_false] at a b ⊢
    have down : B.arr w y = south := by
      cases c : B.arr w y
      · have := (B.right w y hi c).1
        omega
      · exact (b w y hi hs c).elim
      · obtain ⟨_,d⟩ := B.left w y hi c
        exact (a (w-1) y (by unfold Inside at *; omega) (by omega) d).elim
      · rfl
      · contradiction
    obtain ⟨_,d⟩ := B.down w y hi down
    rw [show ((p-1+t+2)/2).toNat=w by omega,
        show ((p-1-t+1)/2).toNat=y-1 by omega]
    exact ⟨by omega, iff_of_false (fun g => g d) h⟩

lemma whole (ht : -(n:ℤ) ≤ t) (hw : t < (w:ℤ)) (pos : 0 < n) (pos' : 0 < w)
    (run : ∀ p, birth t - 1 ≤ p → p ≤ death n w t → Active B p t)
    (ca : Clear B (birth t) t) (cz : Clear B (death n w t) t) :
    (0 ≤ t ↔ t < (w:ℤ)-n) := by
  have hz : birth t ≤ death n w t := by unfold birth death; omega
  have fs := first B ht hw pos pos' rfl (run _ le_rfl (by omega)) (run _ (by omega) hz) ca
  have ls := last B ht hw pos pos' rfl (run _ (by omega) (by omega)) (run _ (by omega) le_rfl) cz
  have pass : TrackBit B (birth t) t ↔ TrackBit B (death n w t - 1) t := by
    apply conserved B (by omega) (fun k _ _ => run k (by omega) (by omega)) <;>
      unfold birth death <;> omega
  exact fs.2.symm.trans (pass.trans ls.2)

theorem no_turn (hw : n ≤ w) (hn : 0 < n) (run : ∀ p, Active B p r) :
    (n:ℤ)-1 ≤ (singles B).card := by
  let f : ℤ → ℤ := fun _ => r
  have bound : (paid B f).card ≤ (singles B).card := card_image_le
  suffices (n:ℤ)-1 ≤ (paid B f).card by omega
  apply zero_cost n w r (by omega) (by omega)
  intro t ht eq un
  rw [mem_Ico] at ht
  have both := whole B ht.1 ht.2 hn (by omega)
    (fun p _ _ => switch_parity B eq (run p))
    (clear_of_unpaid B un eq) (clear_of_unpaid B un eq)
  exact ⟨0 ≤ t, fun _ _ => Iff.rfl, fun _ _ => both⟩

variable {u₁ u₂ v₁ v₂ : ℤ}
set_option maxHeartbeats 1600000 in
/-- A genuine board with two interior turns and the indicated alternating
phases has at least 2n-w-3 monomers, counted as actual singleton cells. -/
theorem two_turns (hw : n ≤ w) (hn : 0 < n) (lt : u₁ < u₂)
    (i₁ : Interior n w u₁ v₁) (i₂ : Interior n w u₂ v₂)
    (p₁ : Turn B u₁ v₁) (p₂ : Turn B u₂ v₂)
    (pre : ∀ p, p < u₁ → Active B p (1-r))
    (mid : ∀ p, u₁ ≤ p → p < u₂ → Active B p r)
    (post : ∀ p, u₂ ≤ p → Active B p (1-r)) :
    2*(n:ℤ)-w-3 ≤ (singles B).card := by
  have common : Conserves n w u₁ v₁ u₂ v₂ r := by
    intro t eq lo hi
    exact overlap B p₁ p₂ lt
      (fun k x y => switch_parity B eq (mid k x y))
      (switch_parity B (by omega) (pre _ (by omega)))
      (switch_parity B (by omega) (post _ le_rfl)) lo hi
  have budget := boundary_budget (by omega) i₁ i₂ common
  let f := fun p => if u₁ < p ∧ p < u₂ then r else 1-r
  have sub : charged n w u₁ v₁ u₂ v₂ r ⊆ paid B f := by
    intro t hit
    have ht := (must_pay (by omega) i₁ i₂ common hit).1
    rw [mem_Ico] at ht
    by_contra un
    have free (p : ℤ) (e : t%2 = f p%2) := clear_of_unpaid B un e
    have wholeMid (eq : t%2=r%2) (a : u₁ < birth t) (z : death n w t < u₂) :
        (0 ≤ t ↔ t < (w:ℤ)-n) := by
      have hz : birth t ≤ death n w t := by unfold birth death; omega
      exact whole B ht.1 ht.2 hn (by omega)
        (fun k _ _ => switch_parity B eq (mid k (by omega) (by omega)))
        (free _ (by simpa [f, a, show birth t < u₂ by omega] using eq))
        (free _ (by simpa [f, z, show u₁ < death n w t by omega] using eq))
    unfold Interior at i₁ i₂
    simp only [charged, mem_union, mem_band] at hit
    rcases hit with ((h|h)|(h|h))
    · have h' := wholeMid h.2.2 (by unfold birth; omega) (by unfold death; omega)
      omega
    · have a : birth t < u₁ := by unfold birth; omega
      have act (k : ℤ) (klo : k < u₁) := switch_parity B h.2.2 (pre k klo)
      have clear : Clear B (birth t) t := free _ (by simpa [f,not_lt_of_ge a.le] using h.2.2)
      have s := (first B ht.1 ht.2 hn (by omega) rfl (act _ (by omega)) (act _ a) clear).2
      have pass : TrackBit B (birth t) t ↔ TrackBit B (u₁-1) t := by
        apply conserved B (by omega) (fun k _ _ => act k (by omega)) <;> unfold birth <;> omega
      have atTurn : TrackBit B (u₁-1) t ↔ v₁ ≤ t := by
        apply before_turn B (by simpa using p₁)
          (switch_parity B (by omega) (mid _ (by omega) (by omega))) <;> omega
      have := (s.symm.trans pass).trans atTurn
      omega
    · have z : u₂ < death n w t := by unfold death; omega
      have act (k : ℤ) (klo : u₂ ≤ k) := switch_parity B h.2.2 (post k klo)
      have clear : Clear B (death n w t) t := free _ (by simpa [f,not_lt_of_ge z.le] using h.2.2)
      have s := (last B ht.1 ht.2 hn (by omega) rfl (act _ (by omega)) (act _ z.le) clear).2
      have pass : TrackBit B u₂ t ↔ TrackBit B (death n w t-1) t := by
        apply conserved B (by omega) (fun k l _ => act k l) <;> unfold death <;> omega
      have atTurn : TrackBit B u₂ t ↔ t < v₂ := by
        apply after_turn B p₂
          (switch_parity B (by omega) (mid _ (by omega) (by omega))) <;> omega
      have := (atTurn.symm.trans pass).trans s
      omega
    · have h' := wholeMid h.2.2 (by unfold birth; omega) (by unfold death; omega)
      omega
  have := charged_lower (by omega) i₁ i₂ common
  have := card_le_card sub
  have lim : (paid B f).card ≤ (singles B).card := card_image_le
  omega

end Tatami.Bridge
