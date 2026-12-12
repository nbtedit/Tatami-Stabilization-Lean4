module
public import Tatami.Phase
public import Tatami.Layers
public import Tatami.Tracks

/-! Extend phases on the non-isolated interfaces to a unique schedule. -/
@[expose] public section

namespace Tatami.Core
open Diagonal Diagonal.Arrow Bridge Phase Separation
variable {n w : ℕ} {B C : Board w n} {p q u v r : ℤ}

def Rigid (B : Board w n) (p : ℤ) : Prop :=
  ¬ Layers.Empty B p ∧ (¬ Layers.Empty B (p-1) ∨ ¬ Layers.Empty B (p+1))

theorem inside (h : ¬Layers.Empty B p) : 1 ≤ p ∧ p ≤ (w:ℤ)+n-2 := by
  by_contra bad
  apply h
  constructor
  · intro x y xy eq a
    have := (B.up x y xy a).1
    unfold Inside at xy
    omega
  · intro x y xy eq a
    have := (B.right x y xy a).1
    unfold Inside at xy
    omega

theorem extends_left (hw : n ≤ w) (h : ¬ Layers.Empty B p)
    (prev : ¬ Layers.Empty B (p-1)) (hp : p < n) : ¬ Layers.Empty B (p+1) := by
  intro no
  have := inside h
  apply prev
  rw [show p-1=p+1-2 by omega]
  exact Layers.early B hw (by omega) (by omega) no

theorem extends_right (hw : n ≤ w) (h : ¬ Layers.Empty B p)
    (next : ¬ Layers.Empty B (p+1)) (hp : (w:ℤ) ≤ p) : ¬ Layers.Empty B (p-1) := by
  intro no
  have := inside h
  apply next
  rw [show p+1=p-1+2 by omega]
  exact Layers.late B hw (by omega) (by omega) no

variable (hw : n ≤ w) (hm : (singles B).card < n-1)
include hw hm

theorem middle_rigid : Rigid B n :=
  ⟨Layers.middle B hw hm (by omega) (by omega), Or.inl (Layers.middle B hw hm (by omega) (by omega))⟩

omit hm in
theorem right_rigid (h : Rigid B p) (hp : p < n) : Rigid B (p+1) := by
  have a := h.1
  refine ⟨h.2.elim (fun b => extends_left hw a b hp) id, Or.inl ?_⟩
  simpa using a

theorem left_rigid (h : Rigid B p) (hp : (n:ℤ) < p) : Rigid B (p-1) := by
  have a := h.1
  refine ⟨?_, Or.inr (by simpa using a)⟩
  by_cases lc : p ≤ w
  · exact Layers.middle B hw hm (by omega) (by omega)
  · exact h.2.elim id (fun b => extends_right hw a b (by omega))

theorem rigid_between {p q : ℤ} (hx : Rigid B p) (hy : Rigid B q)
    {j : ℤ} (hj : p ≤ j) (hj' : j ≤ q) : Rigid B j := by
  rcases le_total j (n:ℤ) with h|h
  · by_cases eq : j=p
    · exact eq.symm ▸ hx
    exact rigid_between (right_rigid hw hx (by omega)) hy (by omega) hj'
  · by_cases eq : j=q
    · exact eq.symm ▸ hy
    exact rigid_between hx (left_rigid hw hm hy (by omega)) hj (by omega)
termination_by (q-p).toNat
decreasing_by all_goals omega

theorem bounds :
    ∃ l k, l ≤ k ∧ ∀ i : ℤ, Rigid B i ↔ l ≤ i ∧ i ≤ k := by
  classical
  have core : Rigid B n := middle_rigid hw hm
  have lo : ∃ a : ℕ, Rigid B a := ⟨n,core⟩
  have hi : ∃ b : ℕ, Rigid B ((w:ℤ)+n-b) := ⟨w,by simpa using core⟩
  let l : ℤ := Nat.find lo
  let k : ℤ := (w:ℤ)+n-Nat.find hi
  have hl : Rigid B l := Nat.find_spec lo
  have hk : Rigid B k := Nat.find_spec hi
  have lk (i : ℤ) (h : Rigid B i) : l ≤ i ∧ i ≤ k := by
    have := inside h.1
    have a := Nat.find_min' lo (m:=i.toNat) (by simpa [Int.toNat_of_nonneg (by omega : 0 ≤ i)] using h)
    have b := Nat.find_min' hi (m:=((w:ℤ)+n-i).toNat) (by
      rw [show (w:ℤ)+n-↑((w:ℤ)+n-i).toNat = i by omega]; exact h)
    unfold l k
    omega
  exact ⟨l,k,(lk l hl).2, fun i => ⟨lk i, fun h => rigid_between hw hm hl hk h.1 h.2⟩⟩

omit hw hm

/-- Read the phase. On an empty interface the default is zero. -/
noncomputable def dir (B : Board w n) (p : ℤ) : ℤ := by
  classical
  exact if Active B p 0 then 0 else 1

theorem binary (B : Board w n) (p : ℤ) : dir B p = 0 ∨ dir B p = 1 := by
  unfold dir; split <;> simp

theorem read (B : Board w n) (p : ℤ) : Active B p (dir B p) := by
  unfold dir
  split
  · assumption
  · have := orientation B p
    unfold Active at *
    split_ifs at * <;> first | tauto | omega

theorem forced (h : ¬ Layers.Empty B p) (b : r=0 ∨ r=1) (a : Active B p r) :
    dir B p = r := by
  have x := binary B p
  have y := read B p
  unfold Active at a y
  split at a <;> split at y
  · omega
  · exact (h ⟨a,y⟩).elim
  · exact (h ⟨y,a⟩).elim
  · omega

/-- Outside the rigid interval, continue the phase of the nearest rigid gap. -/
theorem extend (hw : n ≤ w) (hm : (singles B).card < n-1) :
    ∃ f : ℤ → ℤ, (∀ i, f i = 0 ∨ f i = 1) ∧
      (∀ i, Rigid B i → Active B i (f i)) ∧
      (∀ i, f (i-1) ≠ f i → Rigid B (i-1) ∧ Rigid B i) := by
  obtain ⟨l,k,lk,h⟩ := bounds hw hm
  let clip := fun i => max l (min k i)
  refine ⟨fun i => dir B (clip i), fun i => binary _ _, ?_, ?_⟩
  · intro i hi
    have := (h i).mp hi
    change Active B i (dir B (clip i))
    rw [show clip i = i by unfold clip; omega]
    exact read _ _
  · intro i j
    have neq : clip (i-1) ≠ clip i := fun a => j (congrArg (dir B) a)
    rw [h,h]
    unfold clip at neq
    omega

/-- Both signs occur on an interior cut, even when there is a monomer
at its centre. The two test cells lie strictly on either side. -/
theorem witnesses (hi : Interior n w u v) :
    ∃ x y i j : ℕ, Inside w n x y ∧ Inside w n i j ∧
    (x:ℤ)+y=u+1 ∧ (i:ℤ)+j=u+1 ∧
    (x:ℤ)-y < v ∧ v < (i:ℤ)-j ∧ v-2 ≤ (x:ℤ)-y ∧ (i:ℤ)-j ≤ v+2 := by
  let a := (u+v)/2
  let b := (u+v+1)/2+1
  refine ⟨a.toNat,(u+1-a).toNat,b.toNat,(u+1-b).toNat,?_⟩
  unfold a b Inside
  unfold Interior at hi
  omega

lemma no_same (hi : Interior n w u v) (turn : Turn B u v)
    (l : Active B (u-1) r) (k : Active B u r) : False := by
  obtain ⟨x,y,i,j,xy,ij,s,t,a,b,_⟩ := witnesses hi
  have hp := (turn x y xy s).1.mpr a
  have hn := (turn i j ij t).2.mpr b
  have ax := same_axis B xy ij (by omega) hp hn
  have low : Horizontal B (u-1) → B.arr x y ≠ south := by
    intro hh sd
    obtain ⟨_,g⟩ := B.down x y xy sd
    exact hh x (y-1) (by unfold Inside at *; omega) (by omega) g
  have low' : Vertical B (u-1) → B.arr i j ≠ west := by
    intro vv wt
    obtain ⟨_,g⟩ := B.left i j ij wt
    exact vv (i-1) j (by unfold Inside at *; omega) (by omega) g
  unfold Active at l k
  split at l <;> split at k
  · omega
  · exact ax.elim (fun h => k x y xy s h.1) (fun h => low l h.1)
  · exact ax.elim (fun h => low' l h.2) (fun h => k i j ij t h.2)
  · omega
