import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Bound
import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Law

/- Apache-2.0. A query can be moved to the front of any successful chain. -/
namespace OrdinaryQ

theorem Covered.extend {A B q : ℕ} (hc : Covered A q) (hd : A ∣ B) : Covered B q := by
  rcases hc with h|h
  · exact Or.inl h
  refine Or.inr fun z hz => ?_
  obtain ⟨d,hd',ht⟩ := h z hz
  exact ⟨d,dvd_trans hd' hd,ht⟩

theorem Win.shift {m B p : ℕ} (hw : Win m B) (hp : p.Prime) (hn : ¬ p*p ∣ m) :
    Win m (B*p) := by
  induction hw with
  | @finish A q hq ho hf hc hd =>
    have hne : q ≠ p := by rintro rfl; exact hn hd
    exact Win.finish hq ho (hq.not_dvd_mul hf
      ((hq.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq hp).mpr hne))))
      (hc.extend (dvd_mul_right _ _)) hd
  | @more A q hq ho hf hc hd hw ih =>
    by_cases hne : q = p
    · subst q; exact hw
    exact Win.more hq ho (hq.not_dvd_mul hf
      ((hq.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq hp).mpr hne))))
      (hc.extend (dvd_mul_right _ _)) hd (by rw [mul_right_comm]; exact ih)

def Active (B : ℕ) (F : Finset ℕ) (p : ℕ) :=
  p.Prime ∧ 2 < p ∧ ¬ p ∣ B ∧ p ∉ F ∧ Covered B p

def State (B : ℕ) (F : Finset ℕ) (E : Event) (w : ℝ) : Prop :=
  0 < B ∧ Law E F w ∧ (∀ q ∈ F, Nat.Prime q) ∧
  ∀ m, E m → ∀ q ∈ F, 2 < q → q ∣ m → q ∣ B

def good (B : ℕ) (E : Event) : Event := fun m => E m ∧ Win m B

variable {B p : ℕ} {F : Finset ℕ} {E : Event} {w : ℝ}

theorem State.start (h : State B F E w) {m : ℕ} (he : E m) (hw : Win m B) :
    ∃ p, Active B F p ∧ p ∣ m := by
  cases hw with
  | @finish _ p hp ho hf hc hd =>
    have hd' := dvd_of_mul_right_dvd hd
    exact ⟨p,⟨hp,ho,hf,fun h1 => hf (h.2.2.2 m he p h1 ho hd'),hc⟩,hd'⟩
  | @more _ p hp ho hf hc hd _ =>
    exact ⟨p,⟨hp,ho,hf,fun h1 => hf (h.2.2.2 m he p h1 ho hd),hc⟩,hd⟩

theorem State.zero (h : State B F E w) (hs : ¬ ∃ p, Active B F p) (s : Sample) :
    mass s (good B E) = 0 := by
  have h0 : good B E = fun _ => False := by
    ext m
    exact iff_false_intro fun e => by
      obtain ⟨p,hp,_⟩ := h.start e.1 e.2
      exact hs ⟨p,hp⟩
  rw [h0]
  apply tendsto_nhds_unique (mass_lim s _)
  rw [show freq (fun _ => False) = fun _ => 0 by ext; simp [freq]]
  exact tendsto_const_nhds

theorem State.fresh (h : State B F E w) (ha : Active B F p) :
    ∀ q ∈ F, Nat.Coprime q p := fun q hq =>
  (Nat.coprime_primes (h.2.2.1 q hq) ha.1).mpr (fun e => ha.2.2.2.1 (e ▸ hq))

theorem State.no (h : State B F E w) (ha : Active B F p) :
    State B (insert p F) (miss E p) (w-w/p) := by
  refine ⟨h.1,h.2.1.miss_of ha.1.pos (h.fresh ha),?_,?_⟩
  · simpa using And.intro ha.1 h.2.2.1
  intro m he q hq ho hd
  rcases Finset.mem_insert.mp hq with rfl|hq
  · exact (he.2 hd).elim
  exact h.2.2.2 m he.1 q hq ho hd

theorem State.yes (h : State B F E w) (ha : Active B F p) :
    State (B*p) (insert p F) (once E p) (w/p-w/p/p) := by
  refine ⟨Nat.mul_pos h.1 ha.1.pos,h.2.1.once ha.1.pos (h.fresh ha),?_,?_⟩
  · simpa using And.intro ha.1 h.2.2.1
  intro m he q hq ho hd
  rcases Finset.mem_insert.mp hq with rfl|hq
  · exact dvd_mul_left _ _
  exact dvd_mul_of_dvd_left (h.2.2.2 m he.1.1 q hq ho hd) _

theorem State.step (h : State B F E w) (ha : Active B F p) (s : Sample) :
    mass s (good B E) = w/p/p + mass s (good (B*p) (once E p)) +
      mass s (good B (miss E p)) := by
  have hh := h.2.1.twice ha.1.pos (h.fresh ha)
  obtain ⟨hp,ho,hf,_,hc⟩ := ha
  rw [split_mass s (good B E) (fun x => p ∣ x),
      split_mass s (fun x => good B E x ∧ p ∣ x) (fun x => p*p ∣ x),
      ← hh.value s]
  congr 1
  · congr 1
    · apply mass_same
      intro m _
      exact ⟨fun e => ⟨e.1.1.1,e.2⟩,fun e => ⟨⟨⟨e.1,Win.finish hp ho hf hc e.2⟩,
        dvd_of_mul_right_dvd e.2⟩,e.2⟩⟩
    · apply mass_same
      intro m _
      exact ⟨fun e => ⟨⟨⟨e.1.1.1,e.1.2⟩,fun d => e.2 d.2⟩,e.1.1.2.shift hp e.2⟩,
        fun e => ⟨⟨⟨e.1.1.1, Win.more hp ho hf hc e.1.1.2 e.2⟩,e.1.1.2⟩,
          fun d => e.1.2 ⟨e.1.1.1,d⟩⟩⟩
  · apply mass_same
    intro m _
    unfold good miss
    tauto

end OrdinaryQ
