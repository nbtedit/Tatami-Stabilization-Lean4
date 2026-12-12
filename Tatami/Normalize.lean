module

public import Tatami.Layers

/-!
# Reorienting independent two-layer strips

An occupied interface with empty neighbours is an isolated strip.
We can prescribe the active phase of every isolated strip simultaneously.
The resulting board again satisfies the local rule, including at the border.
With fewer than n−1 monomers, each strip is strictly on the rising or
falling side of the layer-length profile. In that range, the change
preserves crossing and monomer counts and is reversed by the old phases.
-/

@[expose] public section

namespace Tatami.Normalize
open Tatami.Diagonal Tatami.Diagonal.Arrow Tatami.Layers Tatami.Bridge Finset

variable {w n : ℕ} (B : Board w n) (f : ℤ → ℤ) {p r : ℤ} {x y : ℕ}

def Flip (p : ℤ) : Prop :=
  ¬ Layers.Empty B p ∧ Layers.Empty B (p-1) ∧ Layers.Empty B (p+1)

theorem not_next (h : Flip B p) : ¬ Flip B (p+1) :=
  fun k => k.1 h.2.2

theorem not_prev (h : Flip B p) : ¬ Flip B (p-1) :=
  fun k => k.1 h.2.1

def lower (w n x y : ℕ) (p r : ℤ) : Arrow :=
  if (p+r)%2 = 1 then (if x < w then east else single)
  else (if y < n then north else single)

def upper (x y : ℕ) (p r : ℤ) : Arrow :=
  if (p+r)%2 = 1 then (if 1 < x then west else single)
  else (if 1 < y then south else single)

open Classical in
noncomputable def patch (x y : ℕ) : Arrow :=
  let i := (x:ℤ)+y-1
  if Inside w n x y then
    if Flip B i then lower w n x y i (f i)
    else if Flip B (i-1) then upper x y (i-1) (f (i-1))
    else B.arr x y
  else B.arr x y

lemma patch_lower (hi : Inside w n x y) (hs : (x:ℤ)+y=p+1) (h : Flip B p) :
    patch B f x y = lower w n x y p (f p) := by
  simp [patch, hi, show (x:ℤ)+y-1=p by omega, h]

lemma patch_upper (hi : Inside w n x y) (hs : (x:ℤ)+y=p+2) (h : Flip B p) :
    patch B f x y = upper x y p (f p) := by
  simp [patch, hi, show (x:ℤ)+y-1=p+1 by omega, not_next B h, h]

lemma patch_same (hi : Inside w n x y) (hs : (x:ℤ)+y=p+1)
    (h : ¬ Flip B p) (k : ¬ Flip B (p-1)) :
    patch B f x y = B.arr x y := by
  simp [patch, hi, show (x:ℤ)+y-1=p by omega, h, k]

lemma no_incoming (hi : Inside w n x y) (hs : (x:ℤ)+y=p+2)
    (empty : Layers.Empty B p) :
    B.arr x y ≠ west ∧ B.arr x y ≠ south := by
  constructor
  · intro a
    obtain ⟨hx,b⟩ := B.left x y hi a
    exact empty.2 (x-1) y (by unfold Inside at *; omega) (by omega) b
  · intro a
    obtain ⟨hy,b⟩ := B.down x y hi a
    exact empty.1 x (y-1) (by unfold Inside at *; omega) (by omega) b

/-- On an interface outside the change set, the outward arrows are unchanged. -/
lemma fixed_out (hi : Inside w n x y) (hs : (x:ℤ)+y=p+1) (h : ¬ Flip B p) :
    (patch B f x y = east ↔ B.arr x y = east) ∧
    (patch B f x y = north ↔ B.arr x y = north) := by
  by_cases k : Flip B (p-1)
  · have emp : Layers.Empty B p := by simpa using k.2.2
    have e := emp.2 x y hi hs
    have a := emp.1 x y hi hs
    rw [patch_upper B f hi (by omega) k]
    simp only [e, a]
    unfold upper
    split <;> split <;> simp
  · rw [patch_same B f hi hs h k]; simp

lemma fixed_in (hi : Inside w n x y) (hs : (x:ℤ)+y=p+2) (h : ¬ Flip B p) :
    (patch B f x y = west ↔ B.arr x y = west) ∧
    (patch B f x y = south ↔ B.arr x y = south) := by
  by_cases k : Flip B (p+1)
  · have emp : Layers.Empty B p := by simpa using k.2.1
    obtain ⟨e,a⟩ := no_incoming B hi hs emp
    rw [patch_lower B f hi (by omega) k]
    simp only [e, a]
    unfold lower
    split <;> split <;> simp
  · rw [patch_same B f hi (by omega) k (by simpa using h)]; simp

noncomputable def place : Placement w n where
  arr := patch B f
  right x y hi a := by
    let i := (x:ℤ)+y-1
    have hs : (x:ℤ)+y=i+1 := by unfold i; omega
    by_cases h : Flip B i
    · rw [patch_lower B f hi hs h] at a
      unfold lower at a
      split at a <;> split at a <;> try contradiction
      rename_i hor hx
      refine ⟨hx, ?_⟩
      rw [patch_upper B f (by unfold Inside at *; omega) (by omega) h]
      simp [upper,hor,show 1 < x+1 by unfold Inside at *; omega]
    · obtain ⟨hx,b⟩ := B.right x y hi ((fixed_out B f hi hs h).1.mp a)
      exact ⟨hx, (fixed_in B f (by unfold Inside at *; omega) (by omega) h).1.mpr b⟩
  up x y hi a := by
    let i := (x:ℤ)+y-1
    have hs : (x:ℤ)+y=i+1 := by unfold i; omega
    by_cases h : Flip B i
    · rw [patch_lower B f hi hs h] at a
      unfold lower at a
      split at a <;> split at a <;> try contradiction
      rename_i vert hy
      refine ⟨hy, ?_⟩
      rw [patch_upper B f (by unfold Inside at *; omega) (by omega) h]
      simp [upper,vert,show 1 < y+1 by unfold Inside at *; omega]
    · obtain ⟨hy,b⟩ := B.up x y hi ((fixed_out B f hi hs h).2.mp a)
      exact ⟨hy, (fixed_in B f (by unfold Inside at *; omega) (by omega) h).2.mpr b⟩
  left x y hi a := by
    let i := (x:ℤ)+y-2
    have hs : (x:ℤ)+y=i+2 := by unfold i; omega
    by_cases h : Flip B i
    · rw [patch_upper B f hi hs h] at a
      unfold upper at a
      split at a <;> split at a <;> try contradiction
      rename_i hor hx
      refine ⟨hx, ?_⟩
      rw [patch_lower B f (by unfold Inside at *; omega) (by omega) h]
      simp [lower,hor,show x-1 < w by unfold Inside at *; omega]
    · obtain ⟨hx,b⟩ := B.left x y hi ((fixed_in B f hi hs h).1.mp a)
      exact ⟨hx, (fixed_out B f (by unfold Inside at *; omega) (by omega) h).1.mpr b⟩
  down x y hi a := by
    let i := (x:ℤ)+y-2
    have hs : (x:ℤ)+y=i+2 := by unfold i; omega
    by_cases h : Flip B i
    · rw [patch_upper B f hi hs h] at a
      unfold upper at a
      split at a <;> split at a <;> try contradiction
      rename_i vert hy
      refine ⟨hy, ?_⟩
      rw [patch_lower B f (by unfold Inside at *; omega) (by omega) h]
      simp [lower,vert,show y-1 < n by unfold Inside at *; omega]
    · obtain ⟨hy,b⟩ := B.down x y hi ((fixed_in B f hi hs h).2.mp a)
      exact ⟨hy, (fixed_out B f (by unfold Inside at *; omega) (by omega) h).2.mpr b⟩

/-- Set the direction of each independent strip to the phase selected by f. -/
noncomputable def reorient : Board w n where
  toPlacement := place B f
  tatami x y hi hx hy := by
    apply (local_iff _ hi hx hy).mpr
    change Pos (patch B f x (y+1)) ∨ Neg (patch B f (x+1) y)
    let i := (x:ℤ)+y
    have left : Inside w n x (y+1) := by unfold Inside at *; omega
    have right : Inside w n (x+1) y := by unfold Inside at *; omega
    have a : (x:ℤ)+(↑(y+1):ℤ)=i+1 := by unfold i; omega
    have b : (↑(x+1):ℤ)+y=i+1 := by unfold i; omega
    by_cases h : Flip B i
    · rw [patch_lower B f left a h, patch_lower B f right b h]
      by_cases e : (i+f i)%2=1
      · left; exact .inl (by simp [lower,e,hx])
      · right; exact .inr (by simp [lower,e,hy])
    by_cases k : Flip B (i-1)
    · rw [patch_upper B f left (by omega) k, patch_upper B f right (by omega) k]
      by_cases e : (i-1+f (i-1))%2=1
      · right; exact .inl (by simp [upper,e,show 1 < x+1 by unfold Inside at *; omega])
      · left; exact .inr (by simp [upper,e,show 1 < y+1 by unfold Inside at *; omega])
    rw [patch_same B f left a h k, patch_same B f right b h k]
    exact adjacent B hi hx hy

theorem outside (hi : ¬ Inside w n x y) : (reorient B f).arr x y = B.arr x y := by
  change patch B f x y = _
  simp [patch,hi]

theorem canonical (h : ∀ x y, ¬ Inside w n x y → B.arr x y = single) :
    ∀ x y, ¬ Inside w n x y → (reorient B f).arr x y = single :=
  fun x y hi => (outside B f hi).trans (h x y hi)

theorem bounds (h : ¬ Layers.Empty B p) :
    1 ≤ p ∧ p ≤ (w:ℤ)+n-2 := by
  rw [empty_iff_count] at h
  have pos : 0 < (outgoing B p).card := Nat.pos_of_ne_zero h
  obtain ⟨⟨x,y⟩,mem⟩ := card_pos.mp pos
  obtain ⟨hi,hs,d|d⟩ := (mem_outgoing B).mp mem
  · have := (B.right _ _ hi d).1
    unfold Inside at hi; omega
  · have := (B.up _ _ hi d).1
    unfold Inside at hi; omega

theorem side (hw : n ≤ w) (hm : (singles B).card < n-1) (h : Flip B p) :
    (1 ≤ p ∧ p+1 < n-1) ∨ ((w:ℤ) < p-1 ∧ p ≤ (w:ℤ)+n-2) := by
  obtain ⟨l,u⟩ := bounds B h.1
  by_cases he : p < (n:ℤ)
  · left
    refine ⟨l,?_⟩
    by_contra! c
    exact middle B hw hm c (by omega) h.2.2
  · right
    refine ⟨?_,u⟩
    by_contra! c
    exact middle B hw hm (by omega) c h.2.1

theorem active (h : Flip B p) : Active (reorient B f) p (f p) := by
  unfold Active
  split <;> rename_i dir
  · intro x y hi hs
    change patch B f x y ≠ north
    rw [patch_lower B f hi hs h]
    simp only [lower,dir,ite_true]
    split <;> simp
  · intro x y hi hs
    change patch B f x y ≠ east
    rw [patch_lower B f hi hs h]
    simp only [lower,dir,ite_false]
    split <;> simp

theorem active_iff (h : ¬ Flip B p) :
    Active (reorient B f) p r ↔ Active B p r := by
  unfold Active
  split
  · constructor
    · intro hh x y hi hs a
      exact hh x y hi hs ((fixed_out B f hi hs h).2.mpr a)
    · intro hh x y hi hs a
      exact hh x y hi hs ((fixed_out B f hi hs h).2.mp a)
  · constructor
    · intro hh x y hi hs a
      exact hh x y hi hs ((fixed_out B f hi hs h).1.mpr a)
    · intro hh x y hi hs a
      exact hh x y hi hs ((fixed_out B f hi hs h).1.mp a)

theorem count_eq (hw : n ≤ w) (hm : (singles B).card < n-1) (p : ℤ) :
    count (reorient B f) p = count B p := by
  by_cases h : Flip B p
  · rcases side B hw hm h with ⟨lo,hi⟩|⟨lo,hi⟩
    · have a := (early_counts B hw (by omega) (by omega) h.2.2).2
      rw [show p+1-1=p by omega] at a
      have full : outgoing (reorient B f) p = layer w n p := by
        refine Subset.antisymm (filter_subset _ _) ?_
        rintro ⟨x,y⟩ mem
        obtain ⟨hc,hs⟩ := mem_layer.mp mem
        refine (mem_outgoing _).mpr ⟨hc,hs,?_⟩
        change patch B f x y = east ∨ patch B f x y = north
        rw [patch_lower B f hc hs h]
        have hx : x < w := by unfold Inside at hc; omega
        have hy : y < n := by unfold Inside at hc; omega
        unfold lower
        split <;> simp
      exact (congrArg Finset.card full).trans a.symm
    · have a := (late_counts B hw (by omega) (by omega) h.2.1).2
      rw [show p-1+1=p by omega,show p-1+2=p+1 by omega] at a
      have full : incoming (reorient B f) (p+1) = layer w n (p+1) := by
        refine Subset.antisymm (filter_subset _ _) ?_
        rintro ⟨x,y⟩ mem
        obtain ⟨hc,hs⟩ := mem_layer.mp mem
        refine (mem_incoming _).mpr ⟨hc,hs,?_⟩
        change patch B f x y = west ∨ patch B f x y = south
        rw [patch_upper B f hc (by omega) h]
        have hx : 1 < x := by unfold Inside at hc; omega
        have hy : 1 < y := by unfold Inside at hc; omega
        unfold upper
        split <;> simp
      have q := congrArg Finset.card full
      rw [card_incoming,show p+1-1=p by omega] at q
      exact q.trans a.symm
  · unfold count outgoing
    congr 1
    refine filter_congr ?_
    rintro ⟨x,y⟩ mem
    obtain ⟨hi,hs⟩ := mem_layer.mp mem
    exact or_congr (fixed_out B f hi hs h).1 (fixed_out B f hi hs h).2

theorem empty_iff (hw : n ≤ w) (hm : (singles B).card < n-1) {i : ℤ} :
    Layers.Empty (reorient B f) i ↔ Layers.Empty B i := by
  rw [empty_iff_count, empty_iff_count, count_eq B f hw hm]

theorem flip_iff (hw : n ≤ w) (hm : (singles B).card < n-1) {i : ℤ} :
    Flip (reorient B f) i ↔ Flip B i := by
  simp only [Flip,empty_iff B f hw hm]

theorem mono_eq (hw : n ≤ w) (hm : (singles B).card < n-1) (p : ℤ) :
    mono (reorient B f) p = mono B p := by
  have a := balance B (p:=p)
  have b := balance (reorient B f) (p:=p)
  rw [count_eq B f hw hm,count_eq B f hw hm] at b
  omega

lemma left_zero : leftSum B 0 = 0 := by
  rw [leftSum,card_eq_zero,eq_empty_iff_forall_notMem]
  rintro ⟨x,y⟩ h
  simp only [mem_filter,singles,mem_product,mem_Icc] at h
  omega

lemma left_full : leftSum B ((w:ℤ)+n) = (singles B).card := by
  unfold leftSum
  refine congrArg Finset.card (filter_true_of_mem ?_)
  rintro ⟨x,y⟩ h
  simp only [singles,mem_filter,mem_product,mem_Icc] at h
  simp only; omega

theorem card_eq (hw : n ≤ w) (hm : (singles B).card < n-1) :
    (singles (reorient B f)).card = (singles B).card := by
  have all (k : ℕ) : leftSum (reorient B f) k = leftSum B k := by
    induction k with
    | zero => simp [left_zero]
    | succ k ih =>
      have old := left_step B (p:=↑(k+1))
      have new := left_step (reorient B f) (p:=↑(k+1))
      rw [mono_eq B f hw hm] at new
      rw [show (↑(k+1):ℤ)-1=k by omega] at new old
      exact new.symm.trans (by rw [ih,old])
  simpa only [Nat.cast_add, left_full] using all (w+n)

lemma incoming_dir (hi : Inside w n x y) (hs : (x:ℤ)+y=p+2)
    (act : Active B p r) :
    (B.arr x y = west → (p+r)%2=1) ∧
    (B.arr x y = south → (p+r)%2≠1) := by
  unfold Active at act
  split at act <;> rename_i dir
  · refine ⟨fun _ => dir,?_⟩
    intro a _
    obtain ⟨hy,b⟩ := B.down _ _ hi a
    exact act x (y-1) (by unfold Inside at *; omega) (by omega) b
  · refine ⟨?_,fun _ => dir⟩
    intro a
    obtain ⟨hx,b⟩ := B.left _ _ hi a
    exact (act (x-1) y (by unfold Inside at *; omega) (by omega) b).elim

/-- The active phase already determines every cell on the smaller layer,
and the partner of each such cell on the larger layer. -/
theorem strip_lower (hw : n ≤ w) (hm : (singles B).card < n-1)
    (h : Flip B p) (act : Active B p r)
    (hi : Inside w n x y) (hs : (x:ℤ)+y=p+1) :
    B.arr x y = lower w n x y p r := by
  obtain ⟨noW,noS⟩ := no_incoming B hi (by omega) h.2.1
  rcases side B hw hm h with ⟨lo,up⟩|⟨lo,up⟩
  · have c := early_full B hw (by omega) (by omega) h.2.2 hi hs
    have hx : x < w := by unfold Inside at hi; omega
    have hy : y < n := by unfold Inside at hi; omega
    unfold Active at act
    unfold lower
    split
    · rename_i hor
      rw [ite_eq_left hor] at act
      exact c.resolve_right (act x y hi hs)
    · rename_i ver
      rw [ite_eq_right ver] at act
      exact c.resolve_left (act x y hi hs)
  · unfold lower
    split
    · rename_i hor
      split
      · rename_i hx
        have next : Inside w n (x+1) y := by unfold Inside at *; omega
        have c := late_full B hw (by omega) (by omega) h.2.1 next (by omega)
        have a := c.resolve_right fun s => (incoming_dir B next (by omega) act).2 s hor
        exact (B.left (x+1) y next a).2
      · rename_i hx
        unfold Active at act; rw [ite_eq_left hor] at act
        have noN := act x y hi hs
        have noE : B.arr x y ≠ east := fun a => hx (B.right x y hi a).1
        cases a : B.arr x y <;> first | rfl | contradiction
    · rename_i ver
      split
      · rename_i hy
        have next : Inside w n x (y+1) := by unfold Inside at *; omega
        have c := late_full B hw (by omega) (by omega) h.2.1 next (by omega)
        have a := c.resolve_left fun s => ver ((incoming_dir B next (by omega) act).1 s)
        exact (B.down x (y+1) next a).2
      · rename_i hy
        unfold Active at act; rw [ite_eq_right ver] at act
        have noE := act x y hi hs
        have noN : B.arr x y ≠ north := fun a => hy (B.up x y hi a).1
        cases a : B.arr x y <;> first | rfl | contradiction

theorem strip_upper (hw : n ≤ w) (hm : (singles B).card < n-1)
    (h : Flip B p) (act : Active B p r)
    (hi : Inside w n x y) (hs : (x:ℤ)+y=p+2) :
    B.arr x y = upper x y p r := by
  obtain ⟨westImp,southImp⟩ := incoming_dir B hi hs act
  have noE := h.2.2.2 x y hi (by omega)
  have noN := h.2.2.1 x y hi (by omega)
  unfold upper
  split
  · rename_i hor
    split
    · rename_i hx
      have prev : Inside w n (x-1) y := by unfold Inside at *; omega
      have a := strip_lower B hw hm h act prev (by omega)
      rw [lower,ite_eq_left hor,ite_eq_left (show x-1 < w by unfold Inside at hi; omega)] at a
      have b := (B.right (x-1) y prev a).2
      rwa [show x-1+1=x by omega] at b
    · rename_i hx
      have noW : B.arr x y ≠ west := fun a => hx (B.left _ _ hi a).1
      have noS : B.arr x y ≠ south := fun a => southImp a hor
      cases a : B.arr x y <;> first | rfl | contradiction
  · rename_i ver
    split
    · rename_i hy
      have prev : Inside w n x (y-1) := by unfold Inside at *; omega
      have a := strip_lower B hw hm h act prev (by omega)
      rw [lower,ite_eq_right ver,ite_eq_left (show y-1 < n by unfold Inside at hi; omega)] at a
      have b := (B.up x (y-1) prev a).2
      rwa [show y-1+1=y by omega] at b
    · rename_i hy
      have noS : B.arr x y ≠ south := fun a => hy (B.down _ _ hi a).1
      have noW : B.arr x y ≠ west := fun a => ver (westImp a)
      cases a : B.arr x y <;> first | rfl | contradiction

/-- Board equality from equality of all arrows, including the exterior. -/
theorem board_ext {C D : Board w n} (same : ∀ x y, C.arr x y = D.arr x y) :
    C = D := by
  cases C with
  | mk c _ =>
    cases D with
    | mk d _ =>
      cases c; cases d
      cases (funext fun x => funext (same x))
      rfl

/-- Only the prescribed phases at isolated strips affect the result. -/
theorem congr_phase (g : ℤ → ℤ)
    (same : ∀ p, Flip B p → f p % 2 = g p % 2) :
    reorient B f = reorient B g := by
  apply board_ext
  intro x y
  by_cases hi : Inside w n x y
  · let p := (x:ℤ)+y-1
    have hs : (x:ℤ)+y = p+1 := by unfold p; omega
    change patch B f x y = patch B g x y
    by_cases h : Flip B p
    · rw [patch_lower B f hi hs h,patch_lower B g hi hs h]
      have := same p h
      unfold lower
      rw [show (p+f p)%2=(p+g p)%2 by omega]
    by_cases k : Flip B (p-1)
    · rw [patch_upper B f hi (by omega) k,patch_upper B g hi (by omega) k]
      have := same _ k
      unfold upper
      rw [show (p-1+f (p-1))%2=(p-1+g (p-1))%2 by omega]
    rw [patch_same B f hi hs h k,patch_same B g hi hs h k]
  · rw [outside B f hi,outside B g hi]

theorem unchanged (hw : n ≤ w) (hm : (singles B).card < n-1)
    (keep : ∀ p, Flip B p → Active B p (f p)) :
    reorient B f = B := by
  apply board_ext
  intro x y
  by_cases hi : Inside w n x y
  · let p := (x:ℤ)+y-1
    have hs : (x:ℤ)+y = p+1 := by unfold p; omega
    change patch B f x y = B.arr x y
    by_cases h : Flip B p
    · rw [patch_lower B f hi hs h,strip_lower B hw hm h (keep p h) hi hs]
    by_cases k : Flip B (p-1)
    · rw [patch_upper B f hi (by omega) k,strip_upper B hw hm k (keep _ k) hi (by omega)]
    exact patch_same B f hi hs h k
  · exact outside B f hi

theorem overwrite (g : ℤ → ℤ) (hw : n ≤ w) (hm : (singles B).card < n-1) :
    reorient (reorient B f) g = reorient B g := by
  apply board_ext
  intro x y
  by_cases hi : Inside w n x y
  · let p := (x:ℤ)+y-1
    have hs : (x:ℤ)+y = p+1 := by unfold p; omega
    change patch (reorient B f) g x y = patch B g x y
    by_cases h : Flip B p
    · rw [patch_lower _ g hi hs ((flip_iff B f hw hm).mpr h),patch_lower B g hi hs h]
    by_cases k : Flip B (p-1)
    · rw [patch_upper _ g hi (by omega) ((flip_iff B f hw hm).mpr k),
        patch_upper B g hi (by omega) k]
    rw [patch_same _ g hi hs ((flip_iff B f hw hm).not.mpr h)
      ((flip_iff B f hw hm).not.mpr k),patch_same B g hi hs h k]
    exact patch_same B f hi hs h k
  · rw [outside _ g hi,outside B f hi,outside B g hi]

/-- The old phases are enough to restore the board. -/
theorem restore (g : ℤ → ℤ) (hw : n ≤ w) (hm : (singles B).card < n-1)
    (keep : ∀ p, Flip B p → Active B p (g p)) :
    reorient (reorient B f) g = B :=
  (overwrite B f g hw hm).trans (unchanged B g hw hm keep)

theorem active_unique {s : ℤ} (h : ¬ Layers.Empty B p)
    (a : Active B p r) (b : Active B p s) : r%2 = s%2 := by
  unfold Active at a b
  split at a <;> split at b
  · omega
  · exact (h ⟨a,b⟩).elim
  · exact (h ⟨b,a⟩).elim
  · omega

open Classical in
/-- Encode the phase by a bit (0 or 1); empty layers choose 0. -/
noncomputable def phase (p : ℤ) : ℤ := if Active B p 0 then 0 else 1

theorem phase_active (p : ℤ) : Active B p (phase B p) := by
  unfold phase
  split
  · assumption
  · rename_i h
    unfold Active at *
    have dir := orientation B p
    split at h <;> split <;> first | omega | exact dir.resolve_left h | exact dir.resolve_right h

theorem phase_bit (p : ℤ) : phase B p = 0 ∨ phase B p = 1 := by
  unfold phase
  split <;> simp

theorem phase_restore (hw : n ≤ w) (hm : (singles B).card < n-1) :
    reorient (reorient B f) (phase B) = B :=
  restore B f _ hw hm fun p _ => phase_active B p

theorem phase_reorient (hw : n ≤ w) (hm : (singles B).card < n-1) (h : Flip B p) :
    phase (reorient B f) p = (f p)%2 := by
  have h' := ((empty_iff B f hw hm).not.mpr h.1)
  have a := active_unique _ h' (phase_active _ p) (active B f h)
  have b := phase_bit (reorient B f) p
  omega

end Tatami.Normalize

