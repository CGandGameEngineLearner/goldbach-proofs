import Conjectures.Goldbach.Ogp06ModelDivisor.TypeI.Scales

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

def hits (H m : ℕ) := (markers H).filter (· ∣ m)

def Hit (H m : ℕ) := (hits H m).Nonempty

def rest (H : ℕ) (g : ℕ → ℂ) (v : ℕ) := g v / ((hits H v).card+1:ℂ)

def packed (H : ℕ) (g b : ℕ → ℂ) (m : ℕ) :=
  ∑ p ∈ hits H m, b (m/p)*g p

lemma rest_le (hg : ∀ n, ‖g n‖ ≤ 1) (H v : ℕ) : ‖rest H g v‖ ≤ 1 := by
  rw [rest,norm_div,← Nat.cast_add_one,Complex.norm_natCast]
  exact div_le_one_of_le₀ ((hg _).trans (by norm_cast;omega)) (by positivity)

lemma hits_le (H : ℕ) (hm : 0 < m) : hits H m ⊆ m.divisors :=
  fun _ hp => Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2,hm.ne'⟩

lemma packed_le (hg : ∀ n, ‖g n‖ ≤ 1) (hb : ∀ n, ‖b₁ n‖ ≤ 1) (H : ℕ) (hm : 0 < m) :
    ‖packed H g b₁ m‖ ≤ (m.divisors.card:ℝ) := by
  refine (norm_sum_le _ _).trans (le_trans (sum_le_card_nsmul _ _ 1 ?_) ?_)
  · intro p hp
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg _)).trans (hb _)
  rw [nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card (hits_le H hm))

lemma hits_mul (hp : p ∈ markers H) (v : ℕ) : hits H (p*v) = insert p (hits H v) := by
  ext q
  simp only [hits,mem_insert,mem_filter]
  by_cases h : q=p
  · subst q;simp [hp]
  by_cases hq : q ∈ markers H
  · have h₁ := markers_prime H _ hq
    have h₂ := markers_prime H _ hp
    have h₃ : ¬ q ∣ p := fun hd => h ((Nat.prime_dvd_prime_iff_eq h₁ h₂).mp hd)
    simp [hq,h₁.dvd_mul,h,h₃]
  simp [h,hq]

lemma packed_piece (hg : ∀ i j, Nat.Coprime i j → g (i*j) = g i * g j)
    (hp : p ∈ markers H) (hv : ¬ p ∣ v) :
    rest H g v * g p = g (p*v) / ((hits H (p*v)).card:ℂ) := by
  have ho : p ∉ hits H v := fun h => hv (mem_filter.mp h).2
  rw [hits_mul hp,card_insert_of_notMem ho,Nat.cast_add_one,rest,
    hg _ _ ((markers_prime H _ hp).coprime_iff_not_dvd.mpr hv),div_mul_eq_mul_div,mul_comm (g v)]

lemma packed_eq (hg : ∀ i j, Nat.Coprime i j → g (i*j) = g i * g j)
    (hm : m ∈ Icc 1 H) (hi : Hit H m) (hs : m ∉ badSquares (markers H) H) :
    packed H g (rest H g) m = g m := by
  have hc : 0 < (hits H m).card := card_pos.mpr hi
  have ht : ∀ p ∈ hits H m, rest H g (m/p)*g p = g m / ((hits H m).card:ℂ) := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    have h₁ : ¬ p ∣ m/p := fun h => hs (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr
      ⟨hm,by simpa only [Nat.mul_div_cancel' hd] using mul_dvd_mul (dvd_refl p) h⟩⟩)
    simpa only [Nat.mul_div_cancel' hd] using packed_piece hg hp h₁
  rw [packed,sum_congr rfl ht,sum_const,nsmul_eq_mul]
  have hn : ((hits H m).card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  field_simp

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

def cut (H : ℕ) := sizeAt (5/100) H

lemma cut_pos (H : ℕ) : 0 < cut H := Real.exp_pos _

def trial (W : ℕ → ℝ) (H : ℕ) (S : Finset ℕ) (n : ℕ) :=
  ∑ d ∈ (Model.short S (cut H)).filter (· ∣ n), profile S (modelCoeff W) d

lemma trial_eq (hw : Weight W) (hs : PrimeSet S) (hn : 0 < n)
    (ht : (small S n:ℝ) ≤ cut H) : trial W H S n = model S W n := by
  rw [trial,expand_model hw hs hn,divsum]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext d
  rw [mem_filter,short_mem (cut_pos H).le]
  constructor
  · rintro ⟨⟨hf,_⟩,hd⟩
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,hf⟩
  intro hd
  exact ⟨⟨(mem_filter.mp hd).2,(Nat.cast_le.mpr (Nat.le_of_dvd (small_pos hs n)
    (small_full hs hn hd))).trans ht⟩,(Nat.mem_divisors.mp (mem_filter.mp hd).1).1⟩

lemma coeff_bound (f : Form N k χ a) (hs : PrimeSet S) (d : ℕ) :
    |profile S (modelCoeff (wt k a)) d| ≤ prodAt (major (wt k a) 0) d :=
  ((powers_under f.weights 0).coeff (major_tame f 0) hs d).trans
    ((major_tame f 0).le_prodAt hs d)

lemma coeff_sum (f : Form N k χ a) : ∀ᶠ H : ℕ in atTop, ∀ S, PrimeSet S →
    (∑ d ∈ Model.short S (cut H), |profile S (modelCoeff (wt k a)) d|) ≤ (cut H)^2 := by
  obtain ⟨K,hK,h⟩ := (major_tame f 0).toTame.total
  have hc : Zoom cut := sizeAt_zoom (by norm_num) (by norm_num)
  have hf : Tendsto (fun H => ⌊cut H⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hc.grow
  filter_upwards [hf.eventually h,hf.eventually_gt_atTop 0,hc.cap,
    sizeAt_pow (show (0:ℝ)<5/100 by norm_num) K] with H ht hu hh hr S hs
  refine (sum_le_sum fun d _ => (coeff_bound f hs d).trans (le_abs_self _)).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans
    (ht.trans ?_))
  have h₁ := Nat.floor_le (cut_pos H).le
  have h₂ := Real.log_le_log (Nat.cast_pos.mpr hu) (h₁.trans hh)
  rw [sq]
  exact mul_le_mul h₁ ((Real.rpow_le_rpow (log_nn _) h₂ hK.le).trans hr)
    (Real.rpow_nonneg (log_nn _) _) (cut_pos _).le

lemma room_cut (b : ℕ) : ∀ᶠ H : ℕ in atTop, cut H ^ 2 * (H / margin H) ≤ rate H (-(b:ℝ)) := by
  filter_upwards [logs.eventually_gt_atTop 0,
    sizeAt_pow (show (0:ℝ)<5/100 by norm_num) (b:ℝ),scale_law 1 3 (by norm_num)
      (show (5/100:ℝ)<8/100 by norm_num)] with H hl ht hr
  have hh := cut_pos H
  change log H ^ (b:ℝ) ≤ cut H at ht
  rw [one_mul] at hr
  rw [Model.rate,Real.rpow_neg hl.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    ← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (margin_pos H)]
  calc
    _ = H*(cut H ^ 2 * log H ^ (b:ℝ)) := by ring
    _ ≤ H*margin H := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ht
      (sq_nonneg _)).trans (by rw [← pow_succ];exact hr)) (by positivity)

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

lemma regroup (hy : Y₀ ≤ H) (hp : 0 < p) (g b Z : ℕ → ℂ) :
    (∑ v ∈ Icc 1 H, b v*(g p*(if p*v ≤ Y₀ then Z (p*v) else 0))) =
    ∑ m ∈ Icc 1 Y₀, if p ∣ m then b (m/p)*g p*Z m else 0 := by
  simp only [mul_ite,mul_zero]
  rw [← sum_filter,← sum_filter]
  refine sum_bij (fun v _ => p*v) ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hv,ht⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp (mem_Icc.mp hv).1,ht⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  · intro m hm
    obtain ⟨hm,hd⟩ := mem_filter.mp hm
    obtain ⟨hm,h₁⟩ := mem_Icc.mp hm
    exact ⟨m/p,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm hd) hp,
      (Nat.div_le_self _ _).trans (h₁.trans hy)⟩,by rw [Nat.mul_div_cancel' hd];exact h₁⟩,
      Nat.mul_div_cancel' hd⟩
  intro v _
  rw [Nat.mul_div_cancel_left _ hp,mul_assoc]

lemma packed_regroup (hy : Y₀ ≤ H) (g b Z : ℕ → ℂ) :
    (∑ v ∈ Icc 1 H, b v * ∑ p ∈ markers H,
      g p*(if p*v ≤ Y₀ then Z (p*v) else 0)) =
    ∑ m ∈ Icc 1 Y₀, packed H g b m*Z m := by
  simp only [mul_sum,packed,hits,sum_mul,sum_filter,ite_mul,zero_mul]
  rw [sum_comm,sum_comm (s:=Icc 1 Y₀)]
  exact sum_congr rfl fun p hp => regroup hy (markers_prime H _ hp).pos g b Z

def half (W : ℕ → ℝ) (H d n : ℕ) : ℂ :=
  if d ∣ n then ((takeAt W H n-priceSum W H:ℝ):ℂ) else 0

lemma main_eq (hw : Frame W H h) (d : ℕ) (hy : Y₀ ≤ H) (g b : ℕ → ℂ) :
    main W H h d Y₀ g b =
      ∑ m ∈ Icc 1 Y₀, packed H g b m * shifted (half W H d) (-h) m := by
  rw [← packed_regroup hy,main]
  refine sum_congr rfl fun v hv => congrArg (fun z => b v * z)
    (sum_congr rfl fun p hp => ?_)
  have hh := marker_big hp hw.size
  simp only [entry,line_eq hh (mem_Icc.mp hv).1,shifted,half,hop]
  by_cases ht : p*v ≤ Y₀ <;> by_cases hu : d ∣ ((↑(p*v:ℕ):ℤ)+ -h).toNat <;>
    simp only [ht,hu,↓reduceIte,Complex.ofReal_zero]

def markedSet (h : ℤ) (H x : ℕ) :=
  (indices h x).filter (fun n => Hit H (hop h n))

lemma mark_sub (hx : Limits h H x₀) : markedSet h H x₀ ⊆ link h H :=
  (filter_subset _ _).trans hx.sub

lemma packed_back (hw : Frame W H h) (hx : Limits h H x₀) (g b Z : ℕ → ℂ) :
    corr h (markedSet h H x₀) Z (packed H g b) =
    ∑ m ∈ Icc 1 (hop h x₀), packed H g b m * shifted Z (-h) m := by
  rw [markedSet,corr_filter hx.sub (Hit H),corr_flip,indices]
  refine sum_subset ((filter_subset _ _).trans (filter_subset _ _)) ?_
  intro m hm hn
  have h₀ : hits H m = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => hn (mem_filter.mpr
      ⟨mem_filter.mpr ⟨hm,?_⟩,⟨p,hp⟩⟩)
    have he := marker_big (mem_filter.mp hp).1 hw.size
    have he' := Nat.le_of_dvd (mem_Icc.mp hm).1 (mem_filter.mp hp).2
    omega
  simp [packed,h₀]

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

def excessAt (W : ℕ → ℝ) (H n : ℕ) := takeAt W H n - priceSum W H

def cheap (W : ℕ → ℝ) (H : ℕ) (S : Finset ℕ) (n : ℕ) : ℂ :=
  ((trial W H S n * excessAt W H n : ℝ):ℂ)

def residualAt (W : ℕ → ℝ) (H : ℕ) (S : Finset ℕ) (n : ℕ) : ℂ :=
  ((model S W n * excessAt W H n : ℝ):ℂ)

lemma cheap_eq (W : ℕ → ℝ) (H : ℕ) (S : Finset ℕ) (n : ℕ) :
    cheap W H S n = ∑ d ∈ Model.short S (cut H),
      ((profile S (modelCoeff W) d:ℝ):ℂ) * half W H d n := by
  rw [cheap,trial,sum_mul,sum_filter,Complex.ofReal_sum]
  refine sum_congr rfl fun d hd => ?_
  by_cases h : d ∣ n <;> simp [half,h,excessAt]

lemma cheap_corr (W : ℕ → ℝ) (H : ℕ) (S I : Finset ℕ) (h : ℤ) (g : ℕ → ℂ) :
    corr h I (cheap W H S) g =
      ∑ d ∈ Model.short S (cut H), ((profile S (modelCoeff W) d:ℝ):ℂ) * corr h I (half W H d) g := by
  simp only [corr,cheap_eq,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem cheap_saving (f : Form N k χ a) (hh : h ≠ 0) (b : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ S, PrimeSet S → ∀ x, Limits h H x →
      ∀ g, (∀ n, ‖g n‖ ≤ 1) →
      ‖corr h (markedSet h H x) (cheap (wt k a) H S) (packed H g (rest H g))‖ ≤
        Model.rate H (-(b:ℝ)) := by
  filter_upwards [frames f hh,saving f hh,room_cut b,coeff_sum f]
    with H hw hs hr hc S hS x hx g hg
  have hy : hop h x ≤ H := by have := hx.exchange;omega
  rw [cheap_corr]
  refine (norm_sum_le _ _).trans (le_trans ?_ ((mul_le_mul_of_nonneg_right (hc _ hS)
    (div_nonneg (Nat.cast_nonneg _) (margin_pos _).le)).trans hr))
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨h₁,h₂⟩ := (short_mem (cut_pos H).le).mp hd
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,packed_back hw hx,← main_eq hw d hy]
  exact mul_le_mul_of_nonneg_left (hs d h₁.1 h₂ _ hy g _ hg (rest_le hg H)) (abs_nonneg _)

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

lemma count_one (hn : 0 < n) : (1:ℝ) ≤ n.divisors.card := by exact_mod_cast DeltaTransfer.d_pos hn

lemma abs_excess (he : Estimates W H S C) (hn : 0 < n) :
    |excessAt W H n| ≤ log H ^ (100:ℝ) * n.divisors.card := by
  have hl := he.logpos
  have ha : takeAt W H n ≤ log H ^ (100:ℝ) * n.divisors.card := by
    refine (sum_le_card_nsmul _ _ _ fun m hm =>
      basket_bd he.toData (mem_inter.mp hm).2).trans ?_
    rw [nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inter_subset_left)) (by positivity)
  have hb : priceSum W H ≤ log H ^ (100:ℝ) * n.divisors.card := he.price.trans
    ((Real.rpow_le_rpow_of_exponent_le he.hl (by norm_num : (4164/10000:ℝ) ≤ 100)).trans
      (le_mul_of_one_le_right (by positivity) (count_one hn)))
  rw [excessAt,abs_le]
  constructor <;> linarith only [ha,hb,take_nn he.weights H n,price_nn he.weights H]

lemma trial_bound (f : Form N k χ a) (hs : PrimeSet S) (hn : 0 < n) (H : ℕ) :
    |trial (wt k a) H S n| ≤ (n.divisors.card:ℝ)*prodAt (major (wt k a) 0) n := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_card_nsmul _ _
    (prodAt (major (wt k a) 0) n) ?_) ?_)
  · intro d hd
    obtain ⟨ht,hd⟩ := mem_filter.mp hd
    exact (coeff_bound f hs d).trans ((major_tame f 0).mono_prodAt
      ((short_mem (cut_pos H).le).mp ht).1.1 hn hd)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun d hd =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn.ne'⟩))
    (zero_le_one.trans ((major_tame f 0).one_le _))

lemma abs_times (W : ℕ → ℝ) (hn : 0 < n) (hX : |X| ≤ (n.divisors.card:ℝ)*prodAt (major W 0) n)
    (hY : |Y| ≤ L * n.divisors.card) :
    ‖((X*Y:ℝ):ℂ)‖ ≤ L * prodAt (major W 2) n := by
  have ht : (n.divisors.card:ℝ)^2 * prodAt (major W 0) n = prodAt (major W 2) n := by
    have hh := prod_poly 2 hn
    rw [Nat.cast_pow] at hh
    rw [← hh]
    simpa only [prodAt,profile,pad,prod_mul_distrib] using
      (congrArg (fun A => prodAt A n) (pad_major W 2 0))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,← ht]
  exact (mul_le_mul hX hY (abs_nonneg _) ((abs_nonneg _).trans hX)).trans_eq (by ring)

lemma cheap_bound (f : Form N k χ a) (he : Estimates (wt k a) H S C) (hn : 0 < n) :
    ‖cheap (wt k a) H S n‖ ≤ log H ^ (100:ℝ) * prodAt (major (wt k a) 2) n :=
  abs_times _ hn (trial_bound f he.parts.left hn H) (abs_excess he hn)

lemma residual_bound (f : Form N k χ a) (he : Estimates (wt k a) H S C) (hn : 0 < n) :
    ‖residualAt (wt k a) H S n‖ ≤ log H ^ (100:ℝ) * prodAt (major (wt k a) 2) n := by
  refine abs_times _ hn ?_ (abs_excess he hn)
  rw [abs_of_nonneg (show 0 ≤ model S (wt k a) n from he.weights.pos _)]
  exact (small_control f he.parts.left n).trans (le_mul_of_one_le_left
    (zero_le_one.trans ((major_tame f 0).one_le _)) (count_one hn))

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

def bad (h : ℤ) (H : ℕ) :=
  oversized (sizeAt (1/100)) cut H ∪ shiftedSet h (fun H => badSquares (markers H) H) H

lemma bad_sparse (h : ℤ) : Sparse (bad h) :=
  (sparse_over (sizeAt_fit (show (1/100:ℝ)<5/100 by norm_num))
    (sizeAt_zoom (by norm_num) (by norm_num)) (sizeAt_zoom (by norm_num) (by norm_num))).union
    (marked_sparse.shift h)

lemma bad_eq (hw : Weight W) (hx : Limits h H x₀) (hs : S ⊆ primes (sizeAt (1/100) H))
    (hg : ∀ i j, Nat.Coprime i j → g (i*j) = g i * g j)
    (hn : n ∈ markedSet h H x₀) (hb : n ∉ bad h H) :
    residualAt W H S n * g (hop h n) =
      cheap W H S n * packed H g (rest H g) (hop h n) := by
  have ht := mark_sub hx hn
  have h₀ := link_left h H ht
  have h₁ : 0 < n := (mem_Icc.mp h₀).1
  have hl := primeSet_primes (sizeAt (1/100) H)
  have hS := hl.sub hs
  have h₂ : (small S n:ℝ) ≤ cut H := by
    refine le_trans (Nat.cast_le.mpr (Nat.le_of_dvd (small_pos hl n)
      (small_full hl h₁ (d:=small S n) ?_))) ?_
    · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨small_dvd hS h₁,h₁.ne'⟩,
        (small_smooth hS n).mono hs⟩
    exact le_of_not_gt fun hh => hb (mem_union_left _ (mem_filter.mpr ⟨h₀,hh⟩))
  have h₃ : hop h n ∉ badSquares (markers H) H :=
    fun hq => hb (mem_union_right _ (mem_filter.mpr ⟨ht,hq⟩))
  rw [residualAt,cheap,trial_eq hw hS h₁ h₂,
    packed_eq hg (link_right ht) (mem_filter.mp hn).2 h₃]

def costAt (W : ℕ → ℝ) (H : ℕ) (h : ℤ) (n : ℕ) :=
  (2*log H ^ (100:ℝ))*(prodAt (major W 2) n * prodAt (poly 1) (hop h n))

lemma rough_error (f : Form N k χ a) (he : Estimates (wt k a) H S C)
    (hg : ∀ n, ‖g n‖ ≤ 1) (hn : n ∈ link h H) :
    ‖residualAt (wt k a) H S n * g (hop h n) -
      cheap (wt k a) H S n * packed H g (rest H g) (hop h n)‖ ≤ costAt (wt k a) H h n := by
  have h₁ := (link_mem.mp hn).1.1
  have h₂ := (link_mem.mp hn).2.1
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,costAt,prod_poly 1 h₂,pow_one]
  have hl := he.logpos
  have ht := (hg (hop h n)).trans (count_one h₂)
  refine (add_le_add (mul_le_mul (residual_bound f he h₁) ht (norm_nonneg _)
    (mul_nonneg (by positivity) (zero_le_one.trans ((major_tame f 2).one_le n))))
    (mul_le_mul (cheap_bound f he h₁) (packed_le hg (rest_le hg H) H h₂) (norm_nonneg _)
    (mul_nonneg (by positivity) (zero_le_one.trans ((major_tame f 2).one_le n))))).trans_eq ?_
  ring

lemma bad_cost (f : Form N k χ a) (h : ℤ) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ I ⊆ link h H, I ⊆ bad h H →
      (∑ n ∈ I, costAt (wt k a) H h n) ≤ Model.rate H E := by
  filter_upwards [((major_tame f 2).light 1).sparse (bad_sparse h) (E-101),
    rate_compare 2 (show E-101+100 < E by linarith),logs.eventually_gt_atTop 0]
      with H ht hh hl I hi hb
  rw [← rate_mul hl,mul_comm (Model.rate H (E-101)),← mul_assoc] at hh
  unfold costAt
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (ht h I hi hb) (by positivity)).trans hh

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

lemma change_error (f : Form N k χ a) (h : ℤ) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ S C, Estimates (wt k a) H S C → S ⊆ primes (sizeAt (1/100) H) →
      ∀ x, Limits h H x → ∀ g, (∀ n, ‖g n‖ ≤ 1) →
      (∀ i j, Nat.Coprime i j → g (i*j) = g i * g j) →
    ‖corr h (markedSet h H x) (residualAt (wt k a) H S) g -
      corr h (markedSet h H x) (cheap (wt k a) H S) (packed H g (rest H g))‖ ≤
        Model.rate H E := by
  filter_upwards [bad_cost f h E] with H hh S C he hs x hx g hg hm
  let I := markedSet h H x ∩ bad h H
  have hi : I ⊆ link h H := inter_subset_left.trans (mark_sub hx)
  let F := fun n => residualAt (wt k a) H S n * g (hop h n) -
    cheap (wt k a) H S n * packed H g (rest H g) (hop h n)
  have ht : ∑ n ∈ I, F n = ∑ n ∈ markedSet h H x, F n := by
    refine sum_subset inter_subset_left fun n hn hn' => sub_eq_zero.mpr
      (bad_eq f.weights hx hs hm hn fun hb => hn' (mem_inter.mpr ⟨hn,hb⟩))
  rw [corr,corr,← sum_sub_distrib,← ht]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun n hn => rough_error f he hg (hi hn)).trans
    (hh _ hi inter_subset_right))

theorem bounded_test (f : Form N k χ a) (hh : h ≠ 0) (b : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ S C, Estimates (wt k a) H S C → S ⊆ primes (sizeAt (1/100) H) →
      ∀ x, Limits h H x → Cancellation ((markedSet h H x).image (hop h))
        (shifted (residualAt (wt k a) H S) (-h)) (lossAt H b) := by
  filter_upwards [cheap_saving f hh b,change_error f h (-(b:ℝ))]
    with H hs he S C hw ht x hx g hg _ hm
  rw [← corr_shift (mark_sub hx),lossAt_eq hw.logpos,two_mul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (he S C hw ht _ hx g hg hm)
    (hs S hw.parts.left _ hx g hg))

theorem lifted (f : Form N k χ a) (hh : h ≠ 0)
    (hp : Partner h (wt k a) G r₀) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ S C, Estimates (wt k a) H S C → S ⊆ primes (sizeAt (1/100) H) →
      ∀ x, Limits h H x → ∀ g, Test G g →
      ‖corr h (markedSet h H x) (residualAt (wt k a) H S) g‖ ≤ Model.rate H E := by
  obtain ⟨b,_,hb⟩ := hp.lift 2 100 E
  filter_upwards [hb,bounded_test f hh b] with H hb ht S C hw hs x hx
  exact hb _ (mark_sub hx) _ (fun n hn =>
    residual_bound f hw (link_mem.mp (mark_sub hx hn)).1.1) (ht _ _ hw hs _ hx)

end OGP.Dispersion
end
end

section
noncomputable section
open Finset Filter OGP.Model OGP.Gain OGP.Gain.Pairs OGP.Shift
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Dispersion

variable {N k q d b u m n p j : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {W V F G : ℕ → ℝ} {R X Y Z B C D t : ℝ} {S T : Finset ℕ}

variable {s : ℕ → Finset ℕ} {A : ℕ → ℕ → ℝ} {H : ℕ}

variable {E : ℝ} {P Q : ℕ → Prop}


open Real (exp log)

variable {z r : ℕ → ℝ} {α β δ A₀ K L w : ℝ}

variable {M J : ℕ} {U V₀ D₀ B₀ : ℕ → ℕ → ℝ} {h : ℤ}

variable {e i v l a₀ b₀ : ℕ}

variable {ρ ξ γ ε η : ℝ} {g : ℕ → ℂ}

variable {b₁ b₂ : ℕ → ℂ} {ν : ℕ → ℕ} {r₀ : ℝ} {I I₀ I₁ : Finset ℕ}

open DeltaTransfer (Cancellation)

open OGP.Spectrum
variable {J₀ J₁ x₀ x₁ : ℕ} {σ : Finset Mode} {Z₀ : Column}

variable {x y c t₀ t₁ : ℝ} {P₀ : Finset ℕ → Prop} {T₀ T₁ : Finset ℕ}

variable {r M₁ M₂ Y₀ Y₁ : ℕ} {c₁ c₂ c₃ : ℝ}

open ASingle ASingle.Atypical ChowlaPoolTypeI

lemma unmarked (hH : 16 ≤ H) (hm : ¬ Hit H m) : irregular H 1 m := by
  intro ht
  have hc : 0 < ((range (poolB poolParam H)).filter fun j => hitH poolParam H j m).card :=
    lt_of_lt_of_le (by decide : 0 < 3*1) ht
  obtain ⟨j,hj⟩ := card_pos.mp hc
  obtain ⟨hj,hu⟩ := mem_filter.mp hj
  obtain ⟨p,hp,hd⟩ := (hitH_iff_exists_poolH _ _ _ _).mp hu
  obtain ⟨hp,_,h₁,h₂⟩ := poolH_mem_bounds poolParam_pos poolParam_lt hH (mem_range.mp hj) hp
  refine hm ⟨p,mem_filter.mpr ⟨marker_mem.mpr ⟨hp,?_⟩,hd⟩⟩
  rw [show poolParam / 8 = 1/10 by norm_num [poolParam]] at h₁
  rw [show 1/2 - poolParam / 8 = 4/10 by norm_num [poolParam]] at h₂
  exact ⟨h₁,h₂⟩

lemma residual_price (hw : Weight W) (H : ℕ) (S : Finset ℕ) (n : ℕ) :
    ‖residualAt W H S n‖ ≤ presented W H S n + priceSum W H * model S W n := by
  have hn : 0 ≤ model S W n := hw.pos _
  rw [residualAt,Complex.norm_real,Real.norm_eq_abs,excessAt,mul_sub,
    mul_comm (model S W n) (priceSum W H),← presented]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (presented_nn hw _ _ _),
    abs_of_nonneg (mul_nonneg (price_nn hw _) hn)])

theorem no_prime (f : Form N k χ a) (hp : Partner h (wt k a) G r₀) :
    ∀ᶠ H : ℕ in atTop, ∀ S C, Estimates (wt k a) H S C →
      ∀ I ⊆ link h H, (∀ n ∈ I, ¬Hit H (hop h n)) →
      ∀ g, Test G g → ‖corr h I (residualAt (wt k a) H S) g‖ ≤ Model.rate H (r₀+35/100) := by
  filter_upwards [hp.missing 0 1,eventually_ge_atTop 16,rate_compare 2
    (show r₀+33/100 < r₀+35/100 by linarith)] with H hm hH ht S C hw I hi he g hg
  have hs := fun n hn => unmarked hH (he n hn)
  have h₁ := marked_under f hw.parts.sep
  have h₂ := inside_under f S
  have ha := (missing_le hp hi hs h₁).trans (hm _ h₁ _ hw.load_marked)
  have hb := (missing_le hp hi hs h₂).trans (hm _ h₂ _ hw.load_inside)
  have hx := weighted_rate hw.logpos hw.price (price_nn hw.weights _) hb
  refine (total_two_corr (x:=1) hg hi (V:=prodAt (marked (wt k a) S (Spectrum.both H)))
    (F:=prodAt (inside (wt k a) S)) (y:=priceSum (wt k a) H) ?_).trans ?_
  · intro n hn
    rw [one_mul,inside_eq f hw.parts.left]
    exact (residual_price hw.weights _ _ _).trans (add_le_add
      (presented_le f hw.parts.left hw.hl (link_mem.mp (hi hn)).1.1) le_rfl)
  rw [one_mul]
  have h₃ := ha.trans (rate_mono hw.hl (show r₀+4163/10000-9/100 ≤ r₀+33/100 by linarith))
  have h₄ := hx.trans (rate_mono hw.hl
    (show r₀+1/10000-9/100+4164/10000 ≤ r₀+33/100 by linarith))
  linarith only [h₃,h₄,ht]

theorem type_one (f : Form N k χ a) (hh : h ≠ 0) (hp : Partner h (wt k a) G r₀) :
    ∀ᶠ H : ℕ in atTop, ∀ S C, Estimates (wt k a) H S C → S ⊆ primes (sizeAt (1/100) H) →
      ∀ x, Limits h H x → ∀ g, Test G g →
      ‖corr h (indices h x) (residualAt (wt k a) H S) g‖ ≤ Model.rate H (r₀+2/5) := by
  filter_upwards [lifted f hh hp (r₀+35/100),no_prime f hp,
    rate_compare 2 (show r₀+35/100 < r₀+2/5 by linarith)]
    with H ht hm hu S C hw hs x hx g hg
  rw [corr_split _ _ _ _ (fun n => Hit H (hop h n))]
  rw [two_mul] at hu
  exact (norm_add_le _ _).trans ((add_le_add (ht _ C hw hs _ hx g hg)
    (hm _ C hw _ ((filter_subset _ _).trans hx.sub)
      (fun n hn => (mem_filter.mp hn).2) g hg)).trans hu)

end OGP.Dispersion
end
end
