import Mathlib
import Conjectures.Bsd.ClosureUpperSweetSpotV1
import Conjectures.Bsd.UpperSsFlatsStampV3.Walk
import Conjectures.Bsd.UpperSsFlatsStampV3.Param
import Conjectures.Bsd.UpperSsFlatsStampV3.Form

namespace Conjectures.Bsd.UpperSsFlatsStampV3

open scoped Classical

noncomputable section


def signEnc : SignType → Fin 2 → Bool
  | .zero => ![false, false]
  | .neg => ![true, false]
  | .pos => ![true, true]

def signDec (v : Fin 2 → Bool) : SignType :=
  if v 0 then (if v 1 then SignType.pos else SignType.neg) else SignType.zero

theorem hasGates_prop {α : Type} (f : α → Prop) (B : ℕ) : Conjectures.Bsd.PatchUpperFaithfulV2.V2.HasGates f B := by
  refine ⟨1, 1, fun x _ => decide (f x), fun v => v 0 = true,
    fun _ => Conjectures.Bsd.PatchUpperFaithfulV2.V2.BoolCircuit.var 0, ?_, ?_⟩
  · intro x
    simp [Conjectures.Bsd.PatchUpperFaithfulV2.V2.BoolCircuit.eval]
  · simp [Conjectures.Bsd.PatchUpperFaithfulV2.V2.BoolCircuit.size]

theorem hasGates_sign {α : Type} (f : α → SignType) (B : ℕ) : Conjectures.Bsd.PatchUpperFaithfulV2.V2.HasGates f B := by
  refine ⟨2, 2, fun x => signEnc (f x), signDec, fun j => Conjectures.Bsd.PatchUpperFaithfulV2.V2.BoolCircuit.var j, ?_, ?_⟩
  · intro x
    show signDec (fun j => signEnc (f x) j) = f x
    generalize f x = t
    cases t <;> rfl
  · simp [Conjectures.Bsd.PatchUpperFaithfulV2.V2.BoolCircuit.size]

/-- The shortest-walk tensor price. -/
def wprice {S A : Type} [Fintype S] [Fintype A] (E : A → Bool → S) (c : A → ℝ)
    (hconn : ∀ P : S → Prop, (∀ a : A, 0 < c a → (P (E a false) ↔ P (E a true))) →
      ∀ x y : S, P x → P y)
    (hc : ∀ a, 0 ≤ c a) (y : ℝ) (hy : 0 ≤ y) : Conjectures.Bsd.HwCoreMega.Flats.TensorPrice S where
  d := wdist E c y
  nonneg := wdist_nonneg E c hconn hc y hy
  self_zero := wdist_self E c hconn hc y hy
  symm u v := le_antisymm (wdist_symm_le E c hconn hc y hy u v)
    (wdist_symm_le E c hconn hc y hy v u)
  triangle u v x := wdist_triangle E c hconn hc y hy u v x

theorem balance_single {ι : Type} [Fintype ι] [Subsingleton ι] (i0 : ι) (L H m : ℕ)
    (lo hi : ι → ℕ) (f : ι → ℚ) (hlo : lo i0 = 0) (hhi : hi i0 = 0)
    (hf : f i0 = 0 ∨ f i0 = 1) :
    Conjectures.Bsd.PatchUpperFaithfulV3.V3.BalanceV3 L H m lo hi f := by
  have hsum : ∀ g : ι → ℚ, ∑ i : ι, g i = g i0 := fun g => Fintype.sum_subsingleton g i0
  constructor
  · intro t c ht
    rw [hsum, hlo]
    have h0 := ht 0
    simp only [mul_zero, Nat.cast_zero, add_zero] at h0
    have h1 : (2 : ℚ) ^ c ≤ (2 : ℚ) ^ (c + (m : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rcases hf with h | h
    · rw [h, zero_mul, abs_zero]; positivity
    · rw [h, one_mul]; exact h0.trans h1
  · intro t c ht
    rw [hsum, hlo, hhi]
    obtain ⟨d, hd⟩ := ht 0 0
    simp only [mul_zero, Nat.cast_zero, sub_zero] at hd
    rcases hf with h | h
    · exact ⟨0, by rw [h, zero_mul]; simp⟩
    · refine ⟨2 ^ (L * m) * d, ?_⟩
      rw [h, one_mul, hd]
      push_cast
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 2
      push_cast
      ring

theorem stampAPI : Conjectures.Bsd.PatchUpperFaithfulV3.V3.StampAPIV3 := by
  intro M
  letI := M.finS
  letI := M.finA
  set K : ℕ := Fintype.card M.S with hKdef
  have hK2 : 2 ≤ K := M.size
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  set c : M.A → ℝ := fun a => (M.cost a : ℝ) with hcdef
  have hc : ∀ a, 0 ≤ c a := fun a => by simp only [hcdef]; exact_mod_cast M.nn a
  have hconn : ∀ P : M.S → Prop, (∀ a : M.A, 0 < c a → (P (M.edge a false) ↔ P (M.edge a true))) →
      ∀ x y : M.S, P x → P y :=
    fun P hP => M.connected P (fun a ha => hP a (by simp only [hcdef]; exact_mod_cast ha))
  set E := M.edge with hE
  set Ctot : ℝ := ∑ a, c a with hCtot
  have hCtot0 : 0 ≤ Ctot := Finset.sum_nonneg fun a _ => hc a
  have hcle : ∀ a, c a ≤ Ctot := fun a =>
    Finset.single_le_sum (f := c) (fun a _ => hc a) (Finset.mem_univ a)
  set ε : ℝ := (M.ε : ℝ) with hεdef
  have hε : 0 < ε := by simp only [hεdef]; exact_mod_cast M.pos
  set δ : ℝ := ε / K with hδdef
  have hδ : 0 < δ := div_pos hε hKpos
  have hδK : δ * K = ε := by rw [hδdef]; field_simp
  set Y0 : ℝ := K * Ctot + 1 with hY0
  set J : ℕ := ⌈Y0 / δ⌉₊ with hJdef
  have hJδ : Y0 ≤ (J : ℝ) * δ := by
    have := Nat.le_ceil (Y0 / δ)
    rw [← hJdef] at this
    rwa [div_le_iff₀ hδ] at this
  set B : ℕ := ⌈(J : ℝ) * δ * K⌉₊ + 1 with hBdef
  have hB : (J : ℝ) * δ * K ≤ B := by
    rw [hBdef]; push_cast
    have := Nat.le_ceil ((J : ℝ) * δ * K)
    linarith
  refine ⟨K, by omega, ?_⟩
  intro D _ L H _ _
  refine ⟨B, by omega, ?_⟩
  intro r w b hw hb
  -- items and options
  set wd := r.width with hwd
  set re := r.edge with hre
  let opts : Bit wd → Finset (List (M.A × Bool)) := fun β => wopts E (re β.1 false) (re β.1 true)
  have hne : ∀ β, (opts β).Nonempty := fun β => wopts_ne E c hconn _ _
  have hpw : ∀ y : ℝ, ∀ β : Bit wd, pmin opts hne (wpos c) (wzer c) y β =
      wdist E c y (re β.1 false) (re β.1 true) := by
    intro y β; rw [wdist_eq E c hconn]; rfl
  set Mk := r.mark with hMk
  have hsumβ : ∀ y : ℝ, ∑ β : Bit wd, pmin opts hne (wpos c) (wzer c) y β =
      ∑ i : D, (wd i : ℝ) * wdist E c y (re i false) (re i true) := by
    intro y
    simp only [hpw]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hrange : (Finset.range (J + 1)).Nonempty := ⟨0, by simp⟩
  set z0 : ℝ := (Finset.range (J + 1)).sup' hrange
    (fun j => ∑ β : Bit wd, pmin opts hne (wpos c) (wzer c) ((j : ℝ) * δ) β -
      (Mk : ℝ) * ((j : ℝ) * δ)) with hz0
  have hz : ∀ j ≤ J, ∑ β : Bit wd, pmin opts hne (wpos c) (wzer c) ((j : ℝ) * δ) β ≤
      z0 + (Mk : ℝ) * ((j : ℝ) * δ) := by
    intro j hj
    have := Finset.le_sup' (fun j : ℕ => ∑ β : Bit wd, pmin opts hne (wpos c) (wzer c)
      ((j : ℝ) * δ) β - (Mk : ℝ) * ((j : ℝ) * δ)) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    rw [← hz0] at this
    linarith
  have hKm : ∀ β, ∀ o ∈ opts β, wzer c o ≤ K := by
    intro β o ho
    have hlen := ((mem_wopts E _ _ o).1 ho).1
    have := wsum_le_length_nat (fun a => if c a = 0 then 1 else 0) 1
      (fun a => by split_ifs <;> simp) o
    unfold wzer; omega
  have htop : ∀ β, ∀ o ∈ opts β, wpos c o + ((J : ℝ) * δ) * (wzer c o : ℝ) =
      pmin opts hne (wpos c) (wzer c) ((J : ℝ) * δ) β → wzer c o = 0 := by
    intro β o ho heq
    by_contra hne0
    obtain ⟨l0, hl0, hz0'⟩ := wopts_pos E c hconn (re β.1 false) (re β.1 true)
    have h1 := pmin_le opts hne (wpos c) (wzer c) ((J : ℝ) * δ) β l0 hl0
    rw [hz0'] at h1
    simp only [Nat.cast_zero, mul_zero, add_zero] at h1
    have hlen := ((mem_wopts E _ _ l0).1 hl0).1
    have h2 : wpos c l0 ≤ (l0.length : ℝ) * Ctot := wsum_le_length c Ctot hcle l0
    have h3 : (l0.length : ℝ) ≤ K := by exact_mod_cast hlen.le
    have h4 : (l0.length : ℝ) * Ctot ≤ K * Ctot := mul_le_mul_of_nonneg_right h3 hCtot0
    have h5 : 0 ≤ wpos c o := by
      have := wsum_le_sublist c hc (List.nil_sublist o)
      simpa [wsum_nil, wpos] using this
    have h6 : (1 : ℝ) ≤ wzer c o := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne0
    have h7 : (J : ℝ) * δ ≤ (J : ℝ) * δ * (wzer c o : ℝ) := by
      have : 0 ≤ (J : ℝ) * δ := by positivity
      nlinarith
    linarith
  obtain ⟨σ, hσmem, hσm, hσc⟩ := param_route opts hne (wpos c) (wzer c) K hKm δ hδ J Mk z0 hz htop
  have hσ : ∀ β : Bit wd, WOk E (re β.1 false) (σ β) ∧ wend E (re β.1 false) (σ β) = re β.1 true :=
    fun β => ((mem_wopts E _ _ _).1 (hσmem β)).2
  have hσlen : ∀ β, (σ β).length < K := fun β => ((mem_wopts E _ _ _).1 (hσmem β)).1
  -- loads
  have hload_sum : ∑ a : M.A, load wd σ a = ∑ β : Bit wd, (σ β).length := by
    have := sum_load_smul wd σ (fun _ : M.A => (1 : ℕ))
    simp only [smul_eq_mul, mul_one] at this
    rw [this]
    apply Finset.sum_congr rfl
    intro β _
    simp [wsum]
  have hcardBit : Fintype.card (Bit wd) ≤ r.mass := by
    unfold Conjectures.Bsd.HwCoreMega.Flats.Stamp.Request.mass
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Nat.le_add_right _ _
  have hload_le : ∑ a : M.A, load wd σ a ≤ K * r.mass := by
    rw [hload_sum]
    calc ∑ β : Bit wd, (σ β).length ≤ ∑ _β : Bit wd, K :=
          Finset.sum_le_sum fun β _ => (hσlen β).le
      _ = Fintype.card (Bit wd) * K := by simp
      _ ≤ r.mass * K := Nat.mul_le_mul_right _ hcardBit
      _ = K * r.mass := Nat.mul_comm _ _
  have hw' : ∀ a, load wd σ a ≤ w := fun a =>
    le_trans (Finset.single_le_sum (f := fun a => load wd σ a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)) (hload_le.trans hw)
  let F : Conjectures.Bsd.PatchUpperFaithfulV2.V2.StampFormV2 M.S M.A r.width w b :=
    { valid := fun k => k = key0 (b := b) wd σ hw'
      sign := sgn E re wd σ hw' }
  refine ⟨F, ?_⟩
  have hticket : ∀ x, F.ticket (key0 (b := b) wd σ hw') x = Conjectures.Bsd.HwCoreMega.Flats.Stamp.ask x := by
    intro x
    unfold Conjectures.Bsd.PatchUpperFaithfulV2.V2.StampFormV2.ticket
    rw [show (key0 (b := b) wd σ hw').exponent = 0 from rfl, zpow_zero, one_mul]
    exact count_key0 E re wd σ hw' x
  have hsub : Subsingleton {k : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Key M.A w b // F.valid k} :=
    ⟨fun p q => Subtype.ext (p.2.trans q.2.symm)⟩
  have hask : ∀ x : Conjectures.Bsd.HwCoreMega.Flats.Stamp.Pins r.width, Conjectures.Bsd.HwCoreMega.Flats.Stamp.ask x = 0 ∨ Conjectures.Bsd.HwCoreMega.Flats.Stamp.ask x = 1 := by
    intro x; unfold Conjectures.Bsd.HwCoreMega.Flats.Stamp.ask; split_ifs <;> simp
  constructor
  · -- total
    intro x
    rw [finsum_eq_single _ (⟨key0 (b := b) wd σ hw', rfl⟩ : {k // F.valid k})
      (fun j hj => absurd (Subtype.ext j.2) hj)]
    exact hticket x
  · -- balance
    intro x _
    exact balance_single (⟨key0 (b := b) wd σ hw', rfl⟩ : {k // F.valid k}) _ _ _ _ _ _
      rfl rfl (by rw [hticket x]; exact hask x)
  · -- locality
    rintro s k rfl x x' y y' hx hy
    exact locality_key0 E re wd σ hw' hσ s x x' y y' hx hy
  · -- widths
    rintro k rfl
    exact hload_le.trans le_rfl
  · -- mark
    rintro k rfl
    unfold Conjectures.Bsd.HwCoreMega.Flats.Stamp.marked
    have := sum_load_smul wd σ (fun a : M.A => if c a = 0 then (1 : ℕ) else 0)
    have h1 : ∑ a : M.A, (if M.cost a = 0 then ((key0 (b := b) wd σ hw').width a).val else 0) =
        ∑ a : M.A, load wd σ a • (if c a = 0 then (1 : ℕ) else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [hcdef, Rat.cast_eq_zero, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rfl
    rw [h1, this]
    exact hσm
  · -- price
    rintro k rfl z hQ
    have hz0le : z0 ≤ z := by
      apply Finset.sup'_le
      intro j _
      have hy : (0 : ℝ) ≤ (j : ℝ) * δ := by positivity
      have hq := hQ.2 (wprice E c hconn hc ((j : ℝ) * δ) hy) ((j : ℝ) * δ) hy
        (by
          intro a ha
          have := wdist_edge E c hconn hc ((j : ℝ) * δ) hy a
          have hca : c a ≠ 0 := by simp only [hcdef]; exact_mod_cast ha.ne'
          rw [if_neg hca] at this
          exact this)
        (by
          intro a ha
          have := wdist_edge E c hconn hc ((j : ℝ) * δ) hy a
          have hca : c a = 0 := by simp only [hcdef]; exact_mod_cast ha
          rw [if_pos hca] at this
          exact this)
      show _ ≤ z
      rw [hsumβ]
      unfold Conjectures.Bsd.HwCoreMega.Flats.Stamp.distOn at hq
      have : ∑ i : D, (wd i : ℝ) * wdist E c ((j : ℝ) * δ) (re i false) (re i true) ≤
          z + (Mk : ℝ) * ((j : ℝ) * δ) := hq
      linarith
    have hch : Conjectures.Bsd.HwCoreMega.Flats.Stamp.charges M (key0 (b := b) wd σ hw') = ∑ β : Bit wd, wpos c (σ β) := by
      unfold Conjectures.Bsd.HwCoreMega.Flats.Stamp.charges
      have := sum_load_smul wd σ c
      rw [show (∑ β : Bit wd, wpos c (σ β)) = ∑ β : Bit wd, wsum c (σ β) from rfl, ← this]
      apply Finset.sum_congr rfl
      intro a _
      rw [nsmul_eq_mul]
      rfl
    rw [hch]
    have hmass : (Fintype.card (Bit wd) : ℝ) * ε ≤ ε * r.mass := by
      have : (Fintype.card (Bit wd) : ℝ) ≤ r.mass := by exact_mod_cast hcardBit
      nlinarith
    have hlohi : ((((key0 (b := b) wd σ hw').lo.val : ℕ) : ℝ) +
        (((key0 (b := b) wd σ hw').hi.val : ℕ) : ℝ)) = 0 := by
      simp [key0]
    rw [hlohi, mul_zero, add_zero]
    rw [hδK] at hσc
    linarith
  · exact hasGates_prop _ _
  · intro s; exact hasGates_sign _ _

end

end Conjectures.Bsd.UpperSsFlatsStampV3

theorem Conjectures.Bsd.UpperSsFlatsStampV3 :
    (Conjectures.Bsd.UpperSweetSpotV1.SweetFlatsStampV3) :=
  Conjectures.Bsd.UpperSsFlatsStampV3.stampAPI
