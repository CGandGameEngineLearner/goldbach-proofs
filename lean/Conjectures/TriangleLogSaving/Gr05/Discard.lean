import Conjectures.TriangleLogSaving.Gr05.Loss

/- Uses the extra-shift estimates from Loss, via tiphereth-a's Gc07
   and kamyururi's Gf05. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown

def extras (N n u v : ℕ) : Finset ℤ :=
  let U := (u:ℤ)-4*N
  let V := (v:ℤ)-4*N
  {-(n:ℤ), -U-n,-V-n}

def safe (N n u v z : ℕ) : Prop :=
  ∀ a ∈ extras N n u v, ¬((z:ℤ)+a).natAbs.Prime

def safeRows (N n u v : ℕ) := (rows N n u v).filter (safe N n u v)
def safeScore (N n u v : ℕ) := (score N n u v).filter (safe N n u v)

private lemma extraFacts {N n u v : ℕ} (hN : 0 < N) (hn : n ∈ targ N) (hu : u ∈ off N)
    (hv : v ∈ off N) (g : good N u v) {a : ℤ} (ha : a ∈ extras N n u v) :
    |a| ≤ 32*(N:ℤ) ∧ a ∉ form N n u v ∧
    ∀ z ∈ rows N n u v, 4*N ≤ ((z:ℤ)+a).natAbs := by
  simp only [targ, off, mem_Icc, good, extras, mem_insert, mem_singleton] at hn hu hv g ha
  refine ⟨?_,?_,?_⟩
  · rw [abs_le]
    omega
  · simp only [form,tips,mem_insert,mem_singleton]
    omega
  intro z hz
  obtain ⟨hc,hu',hv',_⟩ := mem_filter.mp hz
  have h1 := (mem_Icc.mp hc).2
  have h2 := (mem_Icc.mp hu'.2.1).2
  have h3 := (mem_Icc.mp hv'.2.1).2
  unfold lo at h2 h3
  omega

private lemma smallUnion {N n u v : ℕ} (T : Finset ℕ) (δ w : ℝ) (hd : 0 < δ) (hw : 0 ≤ w)
    (h : ∀ a ∈ extras N n u v, ∀ S : Finset ℕ, S ⊆ T →
      (∀ z ∈ S, ((z:ℤ)+a).natAbs.Prime) → (S.card:ℝ)*w ≤ δ/3*N) :
    ((T \ T.filter (safe N n u v)).card:ℝ)*w ≤ δ*N := by
  let F := fun a : ℤ => T.filter fun (z : ℕ) => ((z:ℤ)+a).natAbs.Prime
  have sub : T \ T.filter (safe N n u v) ⊆ (extras N n u v).biUnion F := by
    intro z hz
    obtain ⟨hz,hb⟩ := mem_sdiff.mp hz
    have hs : ¬ safe N n u v z := fun h => hb (mem_filter.mpr ⟨hz,h⟩)
    unfold safe at hs
    push Not at hs
    obtain ⟨a,ha,hp⟩ := hs
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hz,hp⟩⟩
  have hc : (extras N n u v).card ≤ 3 := by
    simp only [extras]
    exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ (le_of_eq (card_singleton _)))))
  have hu := (card_le_card sub).trans card_biUnion_le
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hw).trans ?_
  rw [Nat.cast_sum, sum_mul]
  refine (sum_le_sum fun a ha => h a ha (F a) (filter_subset ..)
    (fun _ hz => (mem_filter.mp hz).2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (show ((extras N n u v).card:ℝ) ≤ 3 by exact_mod_cast hc)
    (by positivity : 0 ≤ δ/3*N)).trans_eq ?_
  ring

theorem discard (δ : ℝ) (hd : 0 < δ) : ∀ᶠ N : ℕ in atTop, ∀ n ∈ targ N,
    ∀ u ∈ off N, ∀ v ∈ off N, good N u v →
    (((rows N n u v) \ safeRows N n u v).card:ℝ)*(level N)^6*root N ≤ δ*N ∧
    (((score N n u v) \ safeScore N n u v).card:ℝ)*(level N)^7 ≤ δ*N := by
  have lim : Tendsto level atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [loss (δ/3) (by positivity), eventually_ge_atTop 1,
    lim.eventually_ge_atTop 32] with N h hN hl
  intro n hn u hu v hv g
  have hl' : 0 < level N := by linarith
  have hweak : sqrt (level n) < level N := by
    have ht := mem_Icc.mp hn
    have hnr : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have H := Real.log_le_log hnr (by exact_mod_cast ht.2 : (n:ℝ) ≤ 23*N)
    rw [Real.log_mul (by norm_num) (by positivity)] at H
    apply (Real.sqrt_lt' hl').mpr
    unfold level at *
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 23)]
  constructor
  · rw [mul_assoc]
    apply smallUnion (N:=N) (n:=n) (u:=u) (v:=v) _ _ _ hd (by unfold root; positivity)
    intro a ha S hS hp
    obtain ⟨hb,hf,he⟩ := extraFacts hN hn hu hv g ha
    rw [← mul_assoc]
    apply (h n hn u hu v hv g a hb hf).1 S hS
    intro z hz
    rw [(hp z hz).minFac_eq]
    have hs := he z (hS hz)
    exact hweak.trans_le (log_le_log (by positivity) (by exact_mod_cast
      (show N ≤ ((z:ℤ)+a).natAbs by omega)))
  · apply smallUnion (N:=N) (n:=n) (u:=u) (v:=v) _ _ _ hd (by positivity)
    intro a ha S hS hp
    obtain ⟨hb,hf,he⟩ := extraFacts hN hn hu hv g ha
    exact (h n hn u hu v hv g a hb hf).2 S hS
      fun z hz => ⟨he z (mem_filter.mp (hS hz)).1,hp z hz⟩

end Crown
