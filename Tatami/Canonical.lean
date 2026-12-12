module
public import Tatami.Core
public import Tatami.Normalize

/-! Reading the unique central phase change of an arbitrary large board.
A normalized representative is accompanied by its original strip choices. -/
@[expose] public section

namespace Tatami.Core
open Diagonal Diagonal.Arrow Phase Separation Bridge Tracks
open Normalize (Flip reorient)

variable {n w : ℕ} {B : Board w n} {u v r : ℤ}

def Shows (B : Board w n) (u v r : ℤ) : Prop :=
  Normal (reorient B (Tracks.phase u r)) u v r

theorem extend_schedule (hw : n ≤ w) (hm : (singles B).card < n-1) :
    ∃ f, Schedule (reorient B f) f := by
  obtain ⟨f,bin,act,jump⟩ := extend hw hm
  refine ⟨f,bin,?_,?_,?_⟩
  · intro i
    by_cases hf : Flip B i
    · exact Normalize.active _ _ hf
    rw [Normalize.active_iff _ _ hf]
    by_cases he : Layers.Empty B i
    · unfold Active
      split
      · exact he.1
      · exact he.2
    exact act i ⟨he,or_iff_not_imp_left.mpr (fun h k => hf ⟨he,not_not.mp h,k⟩)⟩
  · intro i j
    exact ((Normalize.empty_iff B f hw hm).not.mpr (jump i j).1.1)
  · intro i j
    exact ((Normalize.empty_iff B f hw hm).not.mpr (jump i j).2.1)

theorem exists_shows (hw : n ≤ w)
    (large : ((singles B).card:ℤ) + ((w:ℤ)-n) + 4 ≤ n) :
    ∃ u v r, (r=0 ∨ r=1) ∧ Interior n w u v ∧ Shows B u v r := by
  have hm : (singles B).card < n-1 := by omega
  obtain ⟨f,s⟩ := extend_schedule hw hm
  have card := Normalize.card_eq B f hw hm
  obtain ⟨u,v,r,hr,hi,turn,pre,post⟩ := single_phase s hw (by omega)
  refine ⟨u,v,r,hr,hi,?_⟩
  have fe : Tracks.phase u r = f := by
    funext i
    unfold Tracks.phase
    split
    · exact (pre i ‹_›).symm
    · exact (post i (by omega)).symm
  unfold Shows
  rw [fe]
  refine ⟨turn, fun p h => ?_, fun p h => ?_⟩
  · rw [← pre p h]
    exact s.active _
  · rw [← post p h]
    exact s.active _

theorem more_than_one {v' : ℤ} (hi : Interior n w u v)
    (a : Turn B u v) (b : Turn B u v') : v' ≤ v := by
  let x := ((u+v)/2+1).toNat
  let y := (u+1-x).toNat
  have xy : Inside w n x y := by unfold x y Inside; unfold x; unfold Interior at hi; omega
  have s : (x:ℤ)+y=u+1 := by unfold y x; unfold Interior at hi; omega
  obtain ⟨p,q⟩ := a x y xy s
  obtain ⟨p',q'⟩ := b x y xy s
  have lo : v ≤ (x:ℤ)-y := by unfold x at *; omega
  have up : (x:ℤ)-y ≤ v+1 := by unfold x at *; unfold Interior at hi; omega
  have key := p.symm.trans p'
  have key' := q.symm.trans q'
  omega

theorem busy (hi : Interior n w u v) (turn : Turn B u v) :
    (¬ Layers.Empty B (u-1)) ∧ (¬ Layers.Empty B u) := by
  have all (i : ℤ) (empty : Layers.Empty B i) (t : ℤ) : Active B i t := by
    unfold Active
    split
    · exact empty.1
    · exact empty.2
  exact ⟨fun h => no_same hi turn (all _ h _) (read _ _),
    fun h => no_same hi turn (read _ _) (all _ h _)⟩

theorem locked (hi : Interior n w u v) (turn : Turn B u v) :
    ¬ Flip B (u-1) ∧ ¬ Flip B u := by
  obtain ⟨l,k⟩ := busy hi turn
  exact ⟨fun a => k (by simpa using a.2.2), fun a => l a.2.1⟩

theorem read_back (hw : n ≤ w) (hm : (singles B).card < n-1)
    (hi : Interior n w u v) (showing : Shows B u v r) :
    Turn B u v ∧ Active B (u-1) r := by
  let f := Tracks.phase u r
  have claim : Normal (reorient B f) u v r := showing
  have l := locked hi claim.1
  have left := (Normalize.flip_iff B f hw hm).not.mp l.1
  have right := (Normalize.flip_iff B f hw hm).not.mp l.2
  refine ⟨?_,(Normalize.active_iff B f left).mp (claim.2.1 _ (by omega))⟩
  intro x y xy s
  have e : (reorient B f).arr x y = B.arr x y :=
    Normalize.patch_same B f xy s right left
  have h := claim.1 x y xy s
  rw [e] at h
  exact h

theorem shows_unique {u' v' r' : ℤ}
    (hw : n ≤ w) (hm : (singles B).card < n-1)
    (hr : r=0 ∨ r=1) (hi : Interior n w u v) (s : Shows B u v r)
    (hr' : r'=0 ∨ r'=1) (hi' : Interior n w u' v') (s' : Shows B u' v' r') :
    u=u' ∧ v=v' ∧ r=r' := by
  obtain ⟨t,a⟩ := read_back hw hm hi s
  obtain ⟨t',a'⟩ := read_back hw hm hi' s'
  have lk := locked hi t
  have equ : u=u' := by
    have z : Normal (reorient B (Tracks.phase u' r')) u' v' r' := s'
    rcases lt_trichotomy u u' with lt|eq|gt
    · exact (no_same hi t
        ((Normalize.active_iff B _ lk.1).mp (z.2.1 _ (by omega)))
        ((Normalize.active_iff B _ lk.2).mp (z.2.1 _ lt))).elim
    · exact eq
    · exact (no_same hi t
        ((Normalize.active_iff B _ lk.1).mp (z.2.2 _ (by omega)))
        ((Normalize.active_iff B _ lk.2).mp (z.2.2 _ (by omega)))).elim
  subst u'
  have rEq := Normalize.active_unique _ (busy hi t).1 a a'
  exact ⟨rfl, le_antisymm (more_than_one hi' t' t) (more_than_one hi t t'), by omega⟩

theorem from_normal {f : ℤ → ℤ} (hw : n ≤ w) (hm : (singles B).card < n-1)
    (normal : Normal B u v r) : Shows (reorient B f) u v r := by
  have good (p : ℤ) (_ : Flip B p) : Active B p (Tracks.phase u r p) := by
    unfold Tracks.phase
    split
    · exact normal.2.1 _ ‹_›
    · exact normal.2.2 _ (by omega)
  unfold Shows
  rw [Normalize.overwrite B f _ hw hm, Normalize.unchanged B _ hw hm good]
  exact normal

end Tatami.Core
