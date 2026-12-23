import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Mass
import Mathlib.Data.Nat.Prime.Basic

/- Apache-2.0. Finite divisibility laws under successive queries. -/
namespace OrdinaryQ
open Finset
noncomputable section

def hit (E : Event) (d : ℕ) : Event := fun x => E x ∧ d ∣ x
def miss (E : Event) (d : ℕ) : Event := fun x => E x ∧ ¬ d ∣ x

def Law (E : Event) (F : Finset ℕ) (w : ℝ) : Prop :=
  ∀ (s : Sample) (d : ℕ), 0 < d → (∀ p ∈ F, Nat.Coprime p d) →
    mass s (hit E d) = w / d

variable {E : Event} {F : Finset ℕ} {w : ℝ} {p : ℕ}

theorem Law.value (h : Law E F w) (s : Sample) : mass s E = w := by
  have hv := h s 1 (by decide) (by simp)
  rw [show hit E 1 = E by ext; simp [hit]] at hv
  simpa using hv

theorem Law.nonneg (h : Law E F w) : 0 ≤ w := by
  let u : Sample := ⟨Ultrafilter.of (Filter.atTop : Filter ℕ),Ultrafilter.of_le _⟩
  rw [← h.value u]
  exact mass_nonneg _ _

theorem Law.hit_of (h : Law E F w) (hp : 0 < p) (hf : ∀ q ∈ F, Nat.Coprime q p) :
    Law (hit E p) (insert p F) (w/p) := by
  intro s d hd hc
  have hpd := hc p (mem_insert_self ..)
  have h0 : ∀ q ∈ F, Nat.Coprime q (p*d) :=
    fun q hq => (hf q hq).mul_right (hc q (mem_insert_of_mem hq))
  rw [mass_same s (F:=hit E (p*d)) (fun x _ => by
    simp only [hit, and_assoc]
    exact and_congr_right fun _ => ⟨fun e => hpd.mul_dvd_of_dvd_of_dvd e.1 e.2,
      fun e => ⟨dvd_of_mul_right_dvd e, dvd_of_mul_left_dvd e⟩⟩)]
  rw [h s _ (Nat.mul_pos hp hd) h0, Nat.cast_mul, div_div]

theorem Law.miss_of (h : Law E F w) (hp : 0 < p) (hf : ∀ q ∈ F, Nat.Coprime q p) :
    Law (miss E p) (insert p F) (w-w/p) := by
  intro s d hd hc
  have hv := split_mass s (hit E d) (fun x => p ∣ x)
  rw [h s _ hd (fun q hq => hc q (mem_insert_of_mem hq)),
    mass_same s (F:=hit (hit E p) d) (fun _ _ => by simp [hit,and_assoc,and_comm,and_left_comm]),
    mass_same s (E:=fun x => hit E d x ∧ ¬ p ∣ x) (F:=hit (miss E p) d) (fun _ _ => by unfold hit miss; tauto),
    h.hit_of hp hf s d hd hc] at hv
  rw [sub_div]
  linarith

theorem Law.diff {H : Event} {v : ℝ} (h : Law E F w) (hh : Law H F v)
    (hle : ∀ x, H x → E x) : Law (fun x => E x ∧ ¬ H x) F (w-v) := by
  intro s d hd hc
  have hv := split_mass s (hit E d) H
  have he1 : mass s (fun x => hit E d x ∧ H x) = mass s (hit H d) :=
    mass_same s (fun x _ => ⟨fun e => ⟨e.2,e.1.2⟩,fun e => ⟨⟨hle x e.1,e.2⟩,e.1⟩⟩)
  have he2 : mass s (fun x => hit E d x ∧ ¬ H x) =
      mass s (hit (fun x => E x ∧ ¬ H x) d) :=
    mass_same s (fun _ _ => by unfold hit; tauto)
  rw [h s _ hd hc, he1, he2, hh s d hd hc] at hv
  rw [sub_div]
  linarith

theorem Law.twice (h : Law E F w) (hp : 0 < p) (hf : ∀ q ∈ F, Nat.Coprime q p) :
    Law (hit E (p*p)) (insert p F) (w/p/p) := by
  intro s d hd hc
  rw [show w/p/p = w/((↑(p*p : ℕ)):ℝ) by rw [div_div, Nat.cast_mul]]
  apply h.hit_of (Nat.mul_pos hp hp) (fun q hq => (hf q hq).mul_right (hf q hq)) s d hd
  intro q hq
  rcases mem_insert.mp hq with rfl|h1
  · exact (hc p (mem_insert_self ..)).mul_left (hc p (mem_insert_self ..))
  exact hc q (mem_insert_of_mem h1)

def once (E : Event) (p : ℕ) : Event := fun x => hit E p x ∧ ¬ hit E (p*p) x

theorem Law.once (h : Law E F w) (hp : 0 < p) (hf : ∀ q ∈ F, Nat.Coprime q p) :
    Law (OrdinaryQ.once E p) (insert p F) (w/p-w/p/p) :=
  (h.hit_of hp hf).diff (h.twice hp hf) fun _ e => ⟨e.1,dvd_of_mul_right_dvd e.2⟩

theorem power_law (a : ℕ) : Law (fun x => 2^a ∣ x) {2} (1/(2:ℝ)^a) := by
  intro s d hd h
  have hc := (h 2 (by simp)).pow_left a
  rw [mass_same s (F:=fun x => 2^a*d ∣ x) (fun x _ =>
      ⟨fun e => hc.mul_dvd_of_dvd_of_dvd e.1 e.2,fun e =>
        ⟨dvd_of_mul_right_dvd e,dvd_of_mul_left_dvd e⟩⟩),mult_mass _ _ (by positivity)]
  push_cast
  rw [div_div]

end
end OrdinaryQ
