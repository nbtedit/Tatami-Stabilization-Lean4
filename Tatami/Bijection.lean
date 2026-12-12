module
public import Tatami.Parameters
public import Tatami.Strips

/-! A reversible encoding of all legal tilings. Each admissible key has
one independent bit per isolated strip and one per free nontrivial track. -/
@[expose] public section

namespace Tatami.Encoding
open Diagonal Bridge Tracks Stable Separation Core
open Normalize (reorient Flip)
variable {n d m : ℕ}

/-- Splitting by centre and orientation partitions the actual finite boards. -/
abbrev Family (k : Key n d m) :=
  {B : Matching.Boards (n+d) n m // k.Holds B.1}

noncomputable def partition (large : m+d+4 ≤ n) :
    Matching.Boards (n+d) n m ≃ Σ k : Key n d m, Family k where
  toFun B := ⟨(hasKey large B).choose, B, (hasKey large B).choose_spec⟩
  invFun z := z.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨k,⟨B,h⟩⟩
    have idkey := (hasKey large B).choose.unique (B:=B) large
      (hasKey large B).choose_spec h
    subst k
    rfl

namespace Key
variable (k : Key n d m)
abbrev strips := Strips.stripSet n (n+d) k.u k.a k.r
abbrev tracks := freeSet n (n+d) k.u k.r
abbrev Labels := (↥k.strips → Bool) × (↥k.tracks → Bool)

noncomputable def labels (B : Family k) : k.Labels := by
  classical
  exact (fun p => decide (Normalize.phase B.1.1 p.1 = 1),
         fun t => decide (bit (reorient B.1.1 k.run) t.1))

variable (large : m+d+4 ≤ n)
include large

theorem room : Strips.Room n (n+d:ℕ) k.u k.a := by
  apply Strips.room_of_cost (m:=m) (h:=k.h) (by omega) (by omega)
  rw [show (↑(n+d:ℕ):ℤ)-n = d by omega]
  exact k.pay

theorem label_count : Fintype.card k.Labels = Fintype.card k.Bits := by
  have x := Strips.choices (by omega) (k.room large) (k.middle large) k.r
  rw [k.back, k.axis_eq, show (↑(n+d:ℕ):ℤ)-n = d by omega] at x
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_coe,Fintype.card_coe,Fintype.card_fin,← pow_add,x]

theorem labels_injective : Function.Injective k.labels := by
  intro B C same
  have hw : n ≤ n+d := by omega
  have small (A : Family k) : (singles A.1.1).card < n-1 := by
    rw [A.1.2.2]; omega
  have h : Normal (reorient B.1.1 k.run) k.u k.a k.r := B.2
  have g : Normal (reorient C.1.1 k.run) k.u k.a k.r := C.2
  have norm : reorient B.1.1 k.run = reorient C.1.1 k.run := by
    refine Matching.canonical_ext _ (Normalize.canonical _ _ B.1.2.1)
      (Normalize.canonical _ _ C.1.2.1) (Tracks.unique h g ?_)
    intro t ht
    have e := congrFun (congrArg Prod.snd same) (⟨t,mem_freeSet.mpr ht⟩ : ↥k.tracks)
    simpa [labels] using e
  have flip_eq : reorient (reorient B.1.1 k.run) (Normalize.phase B.1.1) =
      reorient (reorient B.1.1 k.run) (Normalize.phase C.1.1) := by
    apply Normalize.congr_phase
    intro p hp
    have sm := Normalize.card_eq B.1.1 k.run hw (small B)
    have tag : p ∈ k.strips :=
      (Strips.flip_iff h hw (k.room large) (sm ▸ small B)).mp hp
    have e := congrFun (congrArg Prod.fst same) (⟨p,tag⟩ : ↥k.strips)
    have eqv : Normalize.phase B.1.1 p = 1 ↔ Normalize.phase C.1.1 p = 1 := by
      simpa [labels] using e
    have := Normalize.phase_bit B.1.1 p
    have := Normalize.phase_bit C.1.1 p
    omega
  rw [Normalize.phase_restore _ _ hw (small B), norm,
      Normalize.phase_restore _ _ hw (small C)] at flip_eq
  exact Subtype.ext (Subtype.ext flip_eq)

/-- Realize the whole-track choices first. Then overwrite exactly the
independent strips. Normalizing this result recovers the first board. -/
theorem labels_surjective : Function.Surjective k.labels := by
  classical
  intro word
  have hw : n ≤ n+d := by omega
  let free := fun t : ℤ => ∃ i : t ∈ k.tracks, word.2 ⟨t,i⟩ = true
  let save := fun p : ℤ => ∃ i : p ∈ k.strips, word.1 ⟨p,i⟩ = true
  let g := fun p : ℤ => if save p then (1:ℤ) else 0
  obtain ⟨N,nh,nt,can⟩ := realize (k.interior large) k.r free
  have size := k.size large nh
  have small : (singles N).card < n-1 := by omega
  let out : Matching.Boards (n+d) n m :=
    ⟨reorient N g, Normalize.canonical N g can,
      (Normalize.card_eq N g hw small).trans size⟩
  have valid : k.Holds out.1 := from_normal hw small nh
  have back : reorient (reorient N g) k.run = N := by
    rw [Normalize.overwrite N g _ hw small]
    apply Normalize.unchanged N _ hw small
    intro i _
    unfold run Tracks.phase
    split
    · exact nh.2.1 _ ‹_›
    · exact nh.2.2 _ (by omega)
  refine ⟨⟨out,valid⟩,Prod.ext ?_ ?_⟩
  · funext p
    have flip := (Strips.flip_iff nh hw (k.room large) small).mpr p.2
    have e := Normalize.phase_reorient N g hw small flip
    have v : save p.1 ↔ word.1 p = true :=
      ⟨fun ⟨_,eq⟩ => eq, fun eq => ⟨p.2,eq⟩⟩
    by_cases b : word.1 p = true
    · rw [show g p.1 = 1 by unfold g; exact ite_eq_left (v.mpr b)] at e
      simp [labels,out,e,b]
    · rw [show g p.1 = 0 by unfold g; exact ite_eq_right (mt v.mp b)] at e
      simp [labels,out,e,Bool.eq_false_iff.mpr b]
  · funext t
    have h := nt t.1 (mem_freeSet.mp t.2)
    have v : free t.1 ↔ word.2 t = true :=
      ⟨fun ⟨_,eq⟩ => eq, fun eq => ⟨t.2,eq⟩⟩
    simp [labels,out,back,h,v]

noncomputable def encode : Family k ≃ k.Bits :=
  (Equiv.ofBijective k.labels ⟨k.labels_injective large, k.labels_surjective large⟩).trans
    (Fintype.equivOfCardEq (k.label_count large))

end Key

/-- The full tiling-to-code correspondence. It holds also when no such
tilings exist. In that case both sides are empty. -/
noncomputable def equivalence (large : m+d+4 ≤ n) :
    Matching.Boards (n+d) n m ≃ Assembly.Code n d m :=
  ((partition large).trans (Equiv.sigmaCongrRight fun k => k.encode large)).trans
    (grouped n d m).symm

theorem count (large : m+d+4 ≤ n) :
    T n (n+d) m = Stable.total n d m :=
  Assembly.count_of_equiv (equivalence large)

end Tatami.Encoding
