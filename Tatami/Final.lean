module
public import Tatami.Bijection

/-! The actual count stabilizes, with an explicit admissible reference
height whenever admissible heights exist. -/
@[expose] public section

namespace Tatami

/-- One admitted height guarantees that the proposed reference height
has the right area parity as well. -/
theorem reference_parity {n d m : ℕ} (hp : n * (n+d) % 2 = m % 2) :
    (m+d+4) * (m+d+4+d) % 2 = m % 2 := by
  rw [Nat.mul_mod] at hp ⊢
  rcases (show n%2=0 ∨ n%2=1 by omega) with a|a <;>
    rcases (show (m+d+4)%2=0 ∨ (m+d+4)%2=1 by omega) with b|b <;>
    rw [a] at hp <;> rw [b] <;> simp only [zero_mul, one_mul] at hp ⊢ <;> omega

/-- For every admissible height above the bound, compare actual tilings
with actual tilings of the reference rectangle. -/
theorem stabilizes {n d m : ℕ} (large : m+d+4 ≤ n)
    (hp : n * (n+d) % 2 = m % 2) :
    T n (n+d) m = T (m+d+4) (m+d+4+d) m :=
  Assembly.stable_between hp (reference_parity hp)
    (Encoding.count large) (Encoding.count le_rfl)

/-- Erickson, Ruskey, Woodcock and Schurch, Conjecture 3 (2011). -/
theorem conjecture3 : Conjecture3 := by
  intro d m _hm
  exact ⟨m+d+4, by omega, fun _ hn hp => stabilizes hn hp⟩

end Tatami
