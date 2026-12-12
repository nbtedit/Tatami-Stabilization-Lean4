module

public import Tatami.TrackBands
public import Tatami.TrackBuild

/-!
# Locating the half-mats

An ordinary cell knows its active track t. If its track bit is set,
the cell can only use a horizontal domino, and otherwise only a vertical
one. It is a monomer exactly at an unmatched natural endpoint. This
criterion also handles a track consisting of a single cell.
-/

@[expose] public section

namespace Tatami.Tracks

open Tatami.Diagonal Tatami.Diagonal.Arrow
open Tatami.Separation (birth death Interior mem_band)
open Tatami.Bridge (singles)
open Finset

variable {w n x y : ℕ} {u v r p t : ℤ} {B : Board w n}

theorem Normal.draws (h : Normal B u v r) :
    Draws B.arr n w u r (value n w u v r (bit B)) := by
  intro x y hc
  refine ⟨h.east_iff hc,h.north_iff hc,?_,?_⟩
  · rw [west_iff B hc,W]
    apply and_congr_right
    intro hx
    rw [h.east_iff (by unfold Inside at *; omega),
        show (↑(x-1:ℕ):ℤ)+y-1 = (x:ℤ)+y-2 by omega,
        show (↑(x-1:ℕ):ℤ)-y = (x:ℤ)-y-1 by omega]
    exact and_iff_right (by unfold Inside at *; omega)
  · rw [south_iff B hc,S]
    apply and_congr_right
    intro hy
    rw [h.north_iff (by unfold Inside at *; omega),
        show (x:ℤ)+ ↑(y-1:ℕ)-1 = (x:ℤ)+y-2 by omega,
        show (x:ℤ)- ↑(y-1:ℕ)-1 = (x:ℤ)-y by omega]
    exact and_iff_right (by unfold Inside at *; omega)

theorem Normal.center (h : Normal B u v r)
    (hc : Inside w n x y) (hp : (x:ℤ)+y = u+1) :
    B.arr x y = single ↔ (x:ℤ)-y = v := by
  have ⟨a,b⟩ := h.1 x y hc hp
  cases ea : B.arr x y <;> simp [ea,Pos,Diagonal.Neg] at a b ⊢ <;> omega

def Miss (n w t p : ℤ) (b : Prop) : Prop :=
  (p = birth t ∧ ¬(b ↔ 0 ≤ t)) ∨ (p = death n w t ∧ ¬(b ↔ t < w-n))

def Align (p t : ℤ) (x y : ℕ) : Prop :=
  (x:ℤ)+y = p+1 ∧ t ≤ (x:ℤ)-y ∧ (x:ℤ)-y ≤ t+1

lemma align_span (hc : Inside w n x y) (ha : Align p t x y) :
    birth t ≤ p ∧ p ≤ death n w t := by
  unfold Align at ha
  unfold Inside at hc
  unfold birth death
  omega

lemma align_unique {i j : ℕ} (ha : Align p t x y) (hb : Align p t i j) :
    (x,y) = (i,j) := by
  unfold Align at ha hb
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

lemma align_create (lo : birth t ≤ p) (hi : p ≤ death n w t) :
    ∃ x y, Inside w n x y ∧ Align p t x y := by
  refine ⟨((p+t+2)/2).toNat, ((p-t+1)/2).toNat,?_⟩
  unfold birth at lo
  unfold death at hi
  unfold Inside Align
  omega

private theorem single_iff (a : Arrow) :
    a = single ↔ ¬(a = east ∨ a = north ∨ a = west ∨ a = south) := by
  cases a <;> simp

theorem normal_miss {b : ℤ → Prop} (d : Draws B.arr n w u r b)
    (hc : Inside w n x y) (ha : Align p t x y)
    (hp : p ≠ u) (hs : Selected u r p t) :
    B.arr x y = single ↔ Miss n w t p (b t) := by
  have hp' : (x:ℤ)+y-1 = p := by unfold Align at ha; omega
  have hu : phase u r ((x:ℤ)+y-2) = phase u r p := by
    unfold phase; split_ifs <;> omega
  obtain ⟨e,n',w',s⟩ := d x y hc
  rw [single_iff, e,n',w',s]
  unfold E N W S Selected
  rw [hp',hu]
  unfold Selected at hs
  unfold Align at ha
  unfold Inside at hc
  unfold Miss birth death
  rcases (show (x:ℤ)-y = t ∨ (x:ℤ)-y-1 = t by omega) with hq|hq
  · have he : (t-1)%2 ≠ phase u r p%2 := by omega
    simp only [he,hq,hs,false_and,true_and,and_false,false_or]
    by_cases bt : b t <;> simp [bt] <;> omega
  · have he : ((x:ℤ)-y)%2 ≠ phase u r p%2 := by omega
    simp only [he,hq,hs,false_and,true_and,and_false,false_or,or_false]
    by_cases bt : b t <;> simp [bt] <;> omega

theorem Normal.miss (h : Normal B u v r) (hc : Inside w n x y)
    (ha : Align p t x y) (hp : p ≠ u) (hs : Selected u r p t) :
    B.arr x y = single ↔ Miss n w t p (value n w u v r (bit B) t) :=
  normal_miss h.draws hc ha hp hs

/-- Away from the turn a charge can only occur at a natural endpoint. -/
def Locus (n w u r t p : ℤ) (b : Prop) : Prop :=
  birth t ≤ p ∧ p ≤ death n w t ∧ p ≠ u ∧ Selected u r p t ∧ Miss n w t p b

section Arithmetic
variable {n w : ℤ} {b : Prop}

theorem locus_unique (hw : n ≤ w) (mid : w-n < u ∧ u < 2*n)
    (a : Locus n w u r t p b) {p' : ℤ} (c : Locus n w u r t p' b) :
    p = p' := by
  by_cases out : t < 0 ∨ w-n ≤ t
  · have ma := a.2.2.2.2
    have mc := c.2.2.2.2
    unfold Miss at ma mc
    by_cases bt : b <;> simp only [bt,true_iff,false_iff] at ma mc <;> omega
  · have span : birth t < u ∧ u < death n w t := by
      unfold birth death; omega
    unfold Locus Miss Selected phase at a c
    split_ifs at a c <;> omega

theorem fixed_on_span {f : ℤ → Prop} (lo : birth t ≤ u) (hi : u ≤ death n w t) :
    value n w u v r f t ↔ fixed v r t := by
  have notFree : ¬Free n w u r t := by unfold Free; omega
  simp [value, notFree]

theorem locus_index {f : ℤ → Prop} (hw : n ≤ w)
    (mid : w-n < u ∧ u < 2*n)
    (a : Locus n w u r t p (value n w u v r f t)) :
    t ∈ indices n w u v r := by
  obtain ⟨lo,hi,hp,sel,m⟩ := a
  have range : -n ≤ t ∧ t < w :=
    (span_iff hw (by omega)).mp (by omega)
  rw [indices, mem_union, mem_sides hw mid le_rfl]
  by_cases cut : birth t ≤ u ∧ u ≤ death n w t
  · left
    rw [cross,mem_union,front,rear,mem_band,mem_band]
    rw [Miss,fixed_on_span cut.1 cut.2] at m
    unfold Selected phase at sel
    unfold fixed at m
    split_ifs at m sel <;> omega
  · right
    unfold Selected phase at sel
    unfold Whole
    split at sel <;> omega

theorem locus_of_index (hw : n ≤ w) (mid : w-n < u ∧ u < 2*n)
    (hi : Interior n w u v) (h : t ∈ indices n w u v r) (f : ℤ → Prop) :
    ∃ p, Locus n w u r t p (value n w u v r f t) := by
  have range := indices_range hw mid hi h
  have span := (span_iff hw (by omega)).mpr range
  rw [indices, mem_union, mem_sides hw mid le_rfl] at h
  rcases h with a | a
  · have ⟨lo,hi'⟩ := cross_inside hw mid hi a
    rw [cross, mem_union,front,rear,mem_band,mem_band] at a
    rw [fixed_on_span lo hi']
    rcases a with a|a
    · have ha := front_inside hw mid hi (r := r) (t := t) (by rw [front,mem_band]; exact a)
      refine ⟨birth t,le_rfl,span,by omega,?_,Or.inl ⟨rfl,?_⟩⟩
      · unfold Selected phase
        split <;> omega
      · unfold fixed
        split <;> omega
    · have ha := rear_inside hw mid hi (r := r) (t := t) (by rw [rear,mem_band]; exact a)
      refine ⟨death n w t,span,le_rfl,by omega,?_,Or.inr ⟨rfl,?_⟩⟩
      · unfold Selected phase
        split <;> omega
      · unfold fixed
        split <;> omega
  · have hole := a.2.2
    unfold Whole at hole
    have out : t < 0 ∨ w-n ≤ t := by unfold birth death at hole; omega
    by_cases hb : value n w u v r f t ↔ 0 ≤ t
    · refine ⟨death n w t,span,le_rfl,by omega,?_,Or.inr ⟨rfl,?_⟩⟩
      · unfold Selected phase
        split <;> omega
      · rw [hb]
        omega
    · refine ⟨birth t,le_rfl,span,by omega,?_,Or.inl ⟨rfl,hb⟩⟩
      unfold Selected phase
      split <;> omega

end Arithmetic

/-- The exceptional tag w identifies the central monomer. Every other tag
is a selected track number, necessarily smaller than w. -/
def record (w : ℕ) (u r : ℤ) (z : ℕ × ℕ) : ℤ :=
  let p := (z.1:ℤ)+z.2-1
  let q := (z.1:ℤ)-z.2
  if p = u then w else q - (q-phase u r p)%2

lemma record_of_align (ha : Align p t x y) (hp : p ≠ u)
    (sel : Selected u r p t) : record w u r (x,y) = t := by
  unfold record
  dsimp only
  unfold Align at ha
  rw [show (x:ℤ)+y-1 = p by omega, ite_eq_right hp]
  unfold Selected at sel
  omega

lemma mem_singles_iff :
    (x,y) ∈ singles B ↔ Inside w n x y ∧ B.arr x y = single := by
  simp [singles,Inside,and_assoc]

theorem Normal.locate (h : Normal B u v r) (hs : (x,y) ∈ singles B)
    (tag : record w u r (x,y) = t) :
    ((x:ℤ)+y = u+1 ∧ (x:ℤ)-y = v ∧ t = w) ∨
    (Align ((x:ℤ)+y-1) t x y ∧ t < w ∧
      Locus n w u r t ((x:ℤ)+y-1) (value n w u v r (bit B) t)) := by
  obtain ⟨hc,ea⟩ := mem_singles_iff.mp hs
  unfold record at tag
  dsimp only at tag
  split at tag
  · exact .inl ⟨by omega,(h.center hc (by omega)).mp ea,tag.symm⟩
  · have ha : Align ((x:ℤ)+y-1) t x y := by unfold Align; omega
    have ht : t < w := by unfold Inside at hc; omega
    have hp : (x:ℤ)+y-1 ≠ u := by omega
    have sel : Selected u r ((x:ℤ)+y-1) t := by unfold Selected; omega
    have s := align_span hc ha
    exact .inr ⟨ha,ht,s.1,s.2,hp,sel,(h.miss hc ha hp sel).mp ea⟩

theorem Normal.tag_mem (h : Normal B u v r) (hw : n ≤ w)
    (mid : (w:ℤ)-n < u ∧ u < 2*(n:ℤ)) (hs : (x,y) ∈ singles B) :
    record w u r (x,y) ∈ charges n w u v r := by
  rw [charges,mem_union,mem_Ico]
  rcases h.locate hs rfl with ⟨hp,hq,tag⟩|⟨_,_,loc⟩
  · right; omega
  · exact .inl (locus_index (by omega) mid loc)

theorem Normal.tag_inj (h : Normal B u v r) (hw : n ≤ w)
    (mid : (w:ℤ)-n < u ∧ u < 2*(n:ℤ))
    {i j : ℕ} (hs : (x,y) ∈ singles B) (hs' : (i,j) ∈ singles B)
    (he : record w u r (x,y) = record w u r (i,j)) :
    (x,y) = (i,j) := by
  rcases h.locate hs he with ⟨hp,hq,tag⟩|⟨a,lt,loc⟩ <;>
    rcases h.locate hs' rfl with ⟨hp',hq',tag'⟩|⟨a',lt',loc'⟩
  · exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · omega
  · omega
  · have hh := locus_unique (by omega) mid loc loc'
    rw [hh] at a
    exact align_unique a a'

theorem Normal.tag_surj (h : Normal B u v r) (hw : n ≤ w)
    (mid : (w:ℤ)-n < u ∧ u < 2*(n:ℤ)) (hi : Interior n w u v)
    (tag : t ∈ charges n w u v r) :
    ∃ x y, (x,y) ∈ singles B ∧ record w u r (x,y) = t := by
  rw [charges,mem_union,mem_Ico] at tag
  rcases tag with ht|hc
  · obtain ⟨p,lo,z,hp,sel,hm⟩ := locus_of_index (by omega) mid hi ht (bit B)
    obtain ⟨x,y,hxy,ha⟩ := align_create lo z
    exact ⟨x,y,mem_singles_iff.mpr ⟨hxy,(h.miss hxy ha hp sel).mpr hm⟩,
      record_of_align ha hp sel⟩
  · let x := ((u+v+1)/2).toNat
    let y := ((u-v+1)/2).toNat
    have hxy : Inside w n x y := by unfold Interior at hi; unfold x y Inside; omega
    have hp : (x:ℤ)+y = u+1 := by unfold Interior at hi; unfold x y; omega
    have hq : (x:ℤ)-y = v := by unfold Interior at hi; unfold x y; omega
    refine ⟨x,y,mem_singles_iff.mpr ⟨hxy,(h.center hxy hp).mpr hq⟩,?_⟩
    unfold record
    dsimp only
    split <;> omega

theorem Normal.card (h : Normal B u v r) (hi : Interior n w u v)
    (hw : n ≤ w) (mid : (w:ℤ)-n < u ∧ u < 2*(n:ℤ)) :
    (singles B).card = (charges n w u v r).card := by
  apply card_bij (fun z _ => record w u r z)
  · rintro ⟨x,y⟩ hs
    exact h.tag_mem hw mid hs
  · rintro ⟨x,y⟩ hs ⟨i,j⟩ hs' he
    exact h.tag_inj hw mid hs hs' he
  · intro t ht
    obtain ⟨x,y,mem,eq⟩ := h.tag_surj hw mid hi ht
    exact ⟨(x,y),mem,eq⟩

/-- Monomer count from the actual board. The first coordinate is v,
the other is w-u. Incoming parity r encodes a horizontal turn when
(u+r+1) % 2 = 1. -/
theorem Normal.count (h : Normal B u v r) (hi : Interior n w u v)
    (hw : n ≤ w) (mid : (w:ℤ)-n < u ∧ u < 2*(n:ℤ)) :
    ((singles B).card : ℤ) =
      Stable.cost ((w:ℤ)-n) v ((w:ℤ)-u) ((u+r+1)%2)
        (Stable.center n ((w:ℤ)-n) v ((w:ℤ)-u)) := by
  rw [h.card hi hw mid,card_charges (by omega) mid hi]

end Tatami.Tracks

