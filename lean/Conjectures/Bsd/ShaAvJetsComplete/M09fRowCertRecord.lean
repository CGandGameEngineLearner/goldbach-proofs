import Conjectures.Bsd.ShaAvJetsComplete.M06FiniteApi
import Conjectures.Bsd.ShaAvJetsComplete.M09eGauge

/-!
Inertia-block row certificates (`RowCert`) and `Record` shortening/block
decomposition (`rowSpan`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Jets/{RowCert,GaugePath}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA Conjectures.Bsd.ShaAvArenaV2.Pas
open Polynomial Finset Classical

/-! ## Inertia-block algebra (`RowCert`) -/

namespace GaugeExt

variable (D : Script) {p : Nat.Primes}

abbrev Band := Fin (letI := D.field; letI := D.numberField; Module.finrank ℚ D.K + 1)

abbrev Cell (w : letI := D.field; FinEmb D.K p) (τ : D.Br) :=
  {σ : D.Br // D.Block w σ τ}

private lemma isInertia_map_le_one {K : Type} [Field K] [NumberField K]
    {q : Nat.Primes} {w : FinEmb K q} {g : Gal(K/ℚ)} (hg : IsInertia w g)
    {x : K} (hx : ‖w x‖ ≤ 1) : ‖w (g x)‖ ≤ 1 := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  have h1 : ‖w (g x) - w x‖ < 1 := hg x hx
  have h2 : w (g x) = (w (g x) - w x) + w x := by ring
  rw [h2]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le hx)

private lemma isInertia_pow_map_le_one {K : Type} [Field K] [NumberField K]
    {q : Nat.Primes} {w : FinEmb K q} {g : Gal(K/ℚ)} (hg : IsInertia w g)
    (n : ℕ) {x : K} (hx : ‖w x‖ ≤ 1) : ‖w ((g ^ n) x)‖ ≤ 1 := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have heq : (g ^ (n + 1)) x = g ((g ^ n) x) := by
      rw [pow_succ', AlgEquiv.mul_apply]
    rw [heq]
    exact isInertia_map_le_one hg ih

private lemma isInertia_refl {K : Type} [Field K] [NumberField K]
    {q : Nat.Primes} (w : FinEmb K q) : IsInertia w (1 : Gal(K/ℚ)) := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  intro x _; change ‖w x - w x‖ < 1; simp

private lemma isInertia_inv {K : Type} [Field K] [NumberField K]
    {q : Nat.Primes} {w : FinEmb K q} {g : Gal(K/ℚ)} (hg : IsInertia w g) :
    IsInertia w g⁻¹ := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  have hpos : 0 < orderOf g := hfin.orderOf_pos
  have hinv_eq : g⁻¹ = g ^ (orderOf g - 1) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  intro x hx
  have hy : ‖w (g⁻¹ x)‖ ≤ 1 := by rw [hinv_eq]; exact isInertia_pow_map_le_one hg _ hx
  have h1 := hg (g⁻¹ x) hy
  have hgg : g (g⁻¹ x) = x := by
    change (g * g⁻¹) x = x; simp
  rw [hgg, norm_sub_rev] at h1
  exact h1

private lemma isInertia_mul {K : Type} [Field K] [NumberField K]
    {q : Nat.Primes} {w : FinEmb K q} {g₁ g₂ : Gal(K/ℚ)}
    (h₁ : IsInertia w g₁) (h₂ : IsInertia w g₂) : IsInertia w (g₁ * g₂) := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  intro x hx
  have hy : ‖w (g₂ x)‖ ≤ 1 := isInertia_map_le_one h₂ hx
  have h_a : ‖w (g₁ (g₂ x)) - w (g₂ x)‖ < 1 := h₁ (g₂ x) hy
  have h_b : ‖w (g₂ x) - w x‖ < 1 := h₂ x hx
  have hsplit : w ((g₁ * g₂) x) - w x = (w (g₁ (g₂ x)) - w (g₂ x)) + (w (g₂ x) - w x) := by
    change w (g₁ (g₂ x)) - w x = _; ring
  rw [hsplit]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h_a h_b)

variable {D} (g : Gauge D) (w : letI := D.field; FinEmb D.K p) (τ : D.Br)

def RowCert (X : Cell D w τ → D.R) : Prop :=
  letI := D.field; letI := D.idx
  ∀ r : Band D, ∃ C : Band D → D.R, ∀ σ : Cell D w τ,
    (∀ t, (C t).Local (D.emb w σ.val)) ∧
    (∑ t, C t * g.G t.val σ.val) * X σ = g.G r.val σ.val

variable {g w τ} {X Y : Cell D w τ → D.R}

lemma rowCert_fixed (A : D.R) (e : ∀ σ, X σ = A)
    (hu : letI := D.field; letI := D.idx; IsUnit A)
    (hl : letI := D.field; letI := D.idx; ∀ σ : Cell D w τ, (Ring.inverse A).Local (D.emb w σ.val))
    (hc : letI := D.field; letI := D.idx; ∀ r σ, Commute (g.G r σ) A) :
    RowCert g w τ X := by
  letI := D.field; letI := D.idx
  intro r
  refine ⟨fun t => if t = r then Ring.inverse A else 0, fun σ => ⟨fun t => ?_, ?_⟩⟩
  · dsimp only
    split_ifs
    · exact hl σ
    · exact OpAlg.local_zero _
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [e, mul_assoc, (hc _ _).eq, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

private lemma rowCert_compose {R ι : Type*} [Semiring R] [Fintype ι] {x y : R} {r : ι}
    {C g : ι → R} {B : ι → ι → R}
    (hx : ∀ s, (∑ t, B s t * g t) * x = g s)
    (hy : (∑ s, C s * g s) * y = g r) :
    (∑ t, (∑ s, C s * B s t) * g t) * (x * y) = g r := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, ← hy, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hx s]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]

lemma rowCert_mul (hx : RowCert g w τ X) (hy : RowCert g w τ Y) :
    RowCert g w τ (fun σ => letI := D.field; letI := D.idx; X σ * Y σ) := by
  letI := D.field; letI := D.idx
  intro r
  obtain ⟨C, hC⟩ := hy r
  choose B hB using hx
  refine ⟨fun t => ∑ s, C s * B s t, fun σ => ⟨fun t => ?_, ?_⟩⟩
  · exact OpAlg.local_sum Finset.univ (fun s => C s * B s t)
      (fun s _ => OpAlg.local_mul ((hC σ).1 s) ((hB s σ).1 t))
  · exact rowCert_compose (B := B) (C := C) (r := r) (x := X σ) (y := Y σ)
      (g := fun t => g.G t.val σ.val) (fun s => (hB s σ).2) (hC σ).2

lemma of_cells {P : D.Br → D.R → Prop}
    (h : ∀ τ, ∃ X : Cell D w τ → D.R, (∀ σ, P σ.val (X σ)) ∧ RowCert g w τ X) :
    letI := D.field; letI := D.numberField; letI := D.idx
    ∃ X : D.Bop, (∀ σ, P σ (X σ)) ∧
      ∃ C : ℕ → D.Bop, (∀ r, Script.Bop.Local (C r) w ∧ Script.Bop.BlockConst (C r) w) ∧
        (∑ r ∈ Finset.range (Module.finrank ℚ D.K + 1), C r * g.G r) * X = g.G 0 := by
  letI := D.field; letI := D.numberField; letI := D.idx
  have hrel : Equivalence (fun σ τ : D.Br => D.Block w σ τ) := by
    refine ⟨fun σ => ?_, fun {σ τ} h => ?_, fun {σ τ ρ} h1 h2 => ?_⟩
    · change IsInertia w (σ * σ⁻¹); rw [mul_inv_cancel]; exact isInertia_refl w
    · change IsInertia w (τ * σ⁻¹)
      have heq : τ * σ⁻¹ = (σ * τ⁻¹)⁻¹ := by group
      rw [heq]; exact isInertia_inv h
    · change IsInertia w (σ * ρ⁻¹)
      have heq : σ * ρ⁻¹ = (σ * τ⁻¹) * (τ * ρ⁻¹) := by group
      rw [heq]; exact isInertia_mul h1 h2
  let s : Setoid D.Br := ⟨fun σ τ => D.Block w σ τ, hrel⟩
  let rep : D.Br → D.Br := fun σ => (Quotient.mk s σ).out
  let mark (σ : D.Br) : Cell D w (rep σ) :=
    ⟨σ, hrel.symm (Quotient.mk_out (s := s) σ)⟩
  choose X hx hX using h
  choose C hC using fun τ => hX τ 0
  refine ⟨fun σ => X _ (mark σ), fun σ => hx _ (mark σ),
    fun r σ => C (rep σ) (Fin.ofNat _ r), fun r => ⟨fun σ => (hC _ (mark σ)).1 _, ?_⟩, ?_⟩
  · intro σ τ he
    have h' : rep τ = rep σ := congrArg Quotient.out (Quotient.sound (s := s) (hrel.symm he))
    dsimp only
    rw [h']
  · rw [← Fin.sum_univ_eq_sum_range]
    funext σ
    rw [Pi.mul_apply, Finset.sum_apply]
    simp only [Pi.mul_apply, Fin.ofNat_val_eq_self]
    exact (hC _ (mark σ)).2

end GaugeExt

/-! ## `Record` algebra and `rowSpan` -/

namespace Jets

open Conjectures.Bsd.ShaAvJetsComplete.Jet

section RecordAlg

variable {K : Amb} [NumberField K] {I : Type*} {k : ℕ} {p : Nat.Primes}
  {e : ℂ ≃+* Cp p} {Y : I → ℂ[X]} {x : I → Jet k ℂ}

lemma record_shift (h : Record K e Y x) (r : ℕ) :
    Record K e Y (fun i => (Jet.trunc k (Y i)) ^ r * x i) := by
  obtain ⟨f, hf, hfx⟩ := h
  refine ⟨X ^ r * f, mul_mem (pow_mem polys.x _) hf, fun i => ?_⟩
  simp [hfx]

lemma polys_mod {R : Subring ℂ} {f m : ℂ[X]} (hf : f ∈ polys R) (hm : m ∈ polys R)
    (monic : m.Monic) : f %ₘ m ∈ polys R := by
  obtain ⟨f', rfl⟩ := polys.lift.mp hf
  obtain ⟨m', rfl⟩ := polys.lift.mp hm
  have hm' : m'.Monic := Subtype.ext (by
    change R.subtype m'.leadingCoeff = 1
    rw [← Polynomial.leadingCoeff_map_of_injective R.subtype_injective (p := m')]
    exact monic)
  refine polys.lift.mpr ⟨f' %ₘ m', ?_⟩
  exact Polynomial.map_modByMonic R.subtype hm'

lemma record_shorten [Finite I] (h : Record K e Y x) (hy : ∀ i, Y i ∈ polys (slice K e)) :
    ∃ f ∈ polys (slice K e), (∀ i, x i = Jet.trunc k (f.comp (Y i))) ∧
      f.degree < (Nat.card I * k : ℕ) := by
  obtain ⟨g, hg, hgx⟩ := h
  letI := Fintype.ofFinite I
  let M : ℂ[X] := ∏ i : I, (X - C ((Y i).eval 0)) ^ k
  have hm : M ∈ polys (slice K e) := prod_mem fun i _ =>
    pow_mem (sub_mem polys.x (polys.c (polys.eval (hy i) (zero_mem _)))) _
  have monic : M.Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
  refine ⟨g %ₘ M, polys_mod hg hm monic, fun i => ?_, ?_⟩
  · rw [hgx, Jet.trunc_eq, ← sub_comp]
    rw [show g - g %ₘ M = M * (g /ₘ M) from (sub_eq_iff_eq_add'.mpr (modByMonic_add_div g M).symm)]
    obtain ⟨q, hq⟩ : (X - C ((Y i).eval 0)) ^ k ∣ M :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [mul_comp, hq, mul_comp, pow_comp, sub_comp, X_comp, C_comp]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply pow_dvd_pow_of_dvd
    rw [X_dvd_iff]
    simp [coeff_zero_eq_eval_zero]
  · refine (degree_modByMonic_lt _ monic).trans_eq ?_
    rw [degree_eq_natDegree monic.ne_zero,
      natDegree_prod_of_monic _ _ (fun _ _ => (monic_X_sub_C _).pow _)]
    simp [Nat.card_eq_fintype_card, natDegree_pow]

lemma record_blocks [Finite I] (h : Record K e Y x) (hy : ∀ i, Y i ∈ polys (slice K e))
    {n : ℕ} (hn : Nat.card I ≤ n) :
    ∃ c : Fin n → Fin k → K, (∀ r j, (c r j : ℂ) ∈ slice K e) ∧
      ∀ i (l : Fin k), cf l (x i) =
        ∑ r : Fin n, ∑ j : Fin k,
          (c r j : ℂ) * cf l (Jet.trunc k (Y i) ^ (j.val + r.val * k)) := by
  obtain ⟨f, hf, hfx, hd⟩ := record_shorten h hy
  let a : ℕ → K := fun m => ⟨f.coeff m, (polys.cf hf m).1⟩
  refine ⟨fun r j => a (j.val + r.val * k), fun _ _ => polys.cf hf _, fun i l => ?_⟩
  have hd' : f.natDegree < n * k := by
    have : Nonempty I := ⟨i⟩
    rcases eq_or_ne f 0 with rfl | hne
    · rw [natDegree_zero]
      exact Nat.mul_pos (Nat.card_pos.trans_le hn) (Fin.pos l)
    rw [degree_eq_natDegree hne] at hd
    exact (WithBot.coe_lt_coe.mp hd).trans_le (Nat.mul_le_mul_right _ hn)
  rw [hfx, Jet.trunc, aeval_comp]
  rw [f.as_sum_range_C_mul_X_pow' hd', ← Fin.sum_univ_eq_sum_range,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [a, Nat.mul_comm, Jet.algebraMap_eq]

lemma row_cf (x : K) (r : ℕ) (j l : Fin k) :
    (Gauge.rows x k r j l : ℂ) =
      cf l (Jet.trunc k (rowVar (x : ℂ)) ^ (j.val + r * k)) := by
  rw [← map_pow, cf_trunc, rowVar, mul_pow, ← C_pow, coeff_C_mul, coeff_one_add_X_pow]
  simp [Gauge.rows]

lemma cf_prod (p q : Jet k ℂ) (l : Fin k) :
    cf l (p * q) = ∑ j : Fin k, cf j p * toe q j l := by
  have : NeZero k := ⟨(Fin.pos l).ne'⟩
  have h0 (p : Jet k ℂ) (j : Fin k) : toe p 0 j = cf j p := by
    rw [toe_coeff, ite_eq_left (Fin.zero_le _), Fin.val_zero,
      show diff j 0 = j by ext; simp]
  rw [← h0, map_mul, Matrix.mul_apply]
  simp only [h0]

def separate {ι α R : Type*} [Zero R] [DecidableEq ι] (M : ι → Matrix α α R) :
    Matrix (ι × α) (ι × α) R :=
  Matrix.of fun x y => if x.1 = y.1 then M x.1 x.2 y.2 else 0

lemma separate_mul {ι α R : Type*} [NonUnitalNonAssocSemiring R] [Fintype ι] [Fintype α]
    [DecidableEq ι] (M : ι → Matrix α α R) (A : Matrix (ι × α) (ι × α) R) (x y : ι × α) :
    (separate M * A) x y = ∑ j : α, M x.1 x.2 j * A (x.1, j) y := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x.1]
  · simp [separate]
  · intro b _ hb; simp [separate, hb.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma mul_separate {ι α R : Type*} [NonUnitalNonAssocSemiring R] [Fintype ι] [Fintype α]
    [DecidableEq ι] (A : Matrix (ι × α) (ι × α) R) (M : ι → Matrix α α R) (x y : ι × α) :
    (A * separate M) x y = ∑ j : α, A x (y.1, j) * M y.1 j y.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y.1]
  · simp [separate]
  · intro b _ hb; simp [separate, hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma rowSpan [Finite I] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : I → K} {M : I → Matrix (ι × Fin k) (ι × Fin k) K}
    {B : I → Matrix ι ι (Jet k ℂ)}
    (copy : ∀ i, Copy (M i) (flat (B i)))
    (hy : ∀ i, rowVar (h i : ℂ) ∈ polys (slice K e))
    (recB : ∀ x y, Record K e (fun i => rowVar (h i : ℂ)) (fun i => B i x y))
    {n : ℕ} (hn : Nat.card I ≤ n) (r : ℕ) :
    ∃ D : Fin n → Matrix (ι × Fin k) (ι × Fin k) K,
      (∀ s x y, (D s x y : ℂ) ∈ slice K e) ∧
      ∀ i, separate (fun _ => Gauge.rows (h i) k r) * M i =
        ∑ s : Fin n, D s * separate (fun _ => Gauge.rows (h i) k s.val) := by
  choose c mem eq using fun (x y : ι) (j : Fin k) =>
    record_blocks (record_shift (recB x y) (j.val + r * k)) hy hn
  refine ⟨fun s => Matrix.of fun x y => c x.1 y.1 x.2 s y.2, fun _ _ _ => mem .., fun i => ?_⟩
  refine Matrix.ext fun x y => Subtype.ext ?_
  simp only [separate_mul, Matrix.sum_apply, mul_separate, Matrix.of_apply,
    IntermediateField.coe_sum, IntermediateField.coe_mul,
    copy i _ _, flat_apply, row_cf]
  simpa only [cf_prod] using eq x.1 y.1 x.2 i y.2

end RecordAlg

end Jets

end Conjectures.Bsd.ShaAvJetsComplete
