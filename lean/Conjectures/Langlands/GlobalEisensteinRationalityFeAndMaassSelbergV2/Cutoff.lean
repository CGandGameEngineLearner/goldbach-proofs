import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Criterion

namespace GlobalEis
open Filter GlobalSeries AdelicHN IsDedekindDomain
open scoped Classical

variable {I G : Type}

noncomputable def coeffAt (h : G → ℤ) (lift : I → G → G) (tw : Family G)
    (f : G → ℂ) (x : G) := shell (fun i => h (lift i x)) (fun i => tw f 0 (lift i x))

def lower (h : G → ℤ) (lift : I → G → G) (tw : Family G) (f : G → ℂ) :=
  ∀ x, ∃ b : ℤ, ∀ n < b, coeffAt h lift tw f x n = 0

/-- A finite set of section norms rules out arbitrarily small nonzero terms
on any half line of heights bounded above. -/
lemma finite_cut {a : I → ℂ} {d : I → ℤ} {z : ℂ}
    (hz : z ≠ 0) (hz' : ‖z‖ ≤ 1) (hval : (Set.range fun i => ‖a i‖).Finite)
    (hs : Summable (fun i => a i * z ^ d i)) (b : ℤ) :
    {i | a i ≠ 0 ∧ d i ≤ b}.Finite := by
  let S := {r ∈ Set.range (fun i => ‖a i‖) | 0 < r}
  have sm (r : ℝ) (hr : r ∈ S) : {i | ‖a i‖ = r ∧ d i ≤ b}.Finite := by
    have hpos : 0 < r * ‖z‖ ^ b := mul_pos hr.2 (zpow_pos (norm_pos_iff.mpr hz) _)
    have hc := Filter.eventually_cofinite.mp (hs.tendsto_cofinite_zero.norm.eventually
      (gt_mem_nhds (show ‖(0 : ℂ)‖ < r * ‖z‖ ^ b by simpa only [norm_zero] using hpos)))
    apply hc.subset
    rintro i ⟨e,h⟩
    change ¬ ‖a i * z ^ d i‖ < r * ‖z‖ ^ b
    rw [norm_mul,norm_zpow,e,not_lt]
    exact mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr hz) hz' h) hr.2.le
  apply ((hval.sep (fun r => 0 < r)).biUnion sm).subset
  rintro i ⟨ha,hd⟩
  exact Set.mem_biUnion ⟨⟨i,rfl⟩,norm_pos_iff.mpr ha⟩ ⟨rfl,hd⟩

lemma lower_of_cut {h : G → ℤ} {lift : I → G → G} {tw : Family G} {f : G → ℂ}
    (cut : ∀ x, {i | tw f 0 (lift i x) ≠ 0 ∧ h (lift i x) ≤ 0}.Finite) :
    lower h lift tw f := by
  intro x
  obtain ⟨b,hb⟩ := ((cut x).image (fun i => h (lift i x))).bddBelow
  refine ⟨min 0 b,fun n hn => ?_⟩
  unfold coeffAt shell
  refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
  intro i
  have e : h (lift i.val x) = n := i.property
  by_contra ha
  have := hb (show n ∈ (fun i => h (lift i x)) '' {i | tw f 0 (lift i x) ≠ 0 ∧
    h (lift i x) ≤ 0} from ⟨i.val,⟨ha,by omega⟩,e⟩)
  omega

variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  {m : ℕ}

set_option maxHeartbeats 1000000 in
theorem norm_range [Infinite F] [Finite (HeightOneSpectrum S)] [NeZero m]
    (hpart : partProperty R S F) {u : (Adele R S F)ˣ} (hu : uniformScale u)
    {D : H m (Adele R S F) → Space F m → ℤ} (hf : frameProperty m u D)
    {K : Subgroup (Big m (Adele R S F))}
    (hK : (K.subgroupOf (compactGroup (integers R S F) (m+m))).FiniteIndex)
    (iwa : ∀ g : Big m (Adele R S F),
      ∃ (x : Levi m (Adele R S F)) (r : radical (Adele R S F) (m+m) m)
        (k : compactGroup (integers R S F) (m+m)), g = x.val * r.val * k.val)
    {f : Big m (Adele R S F) → ℂ} (hs : SectionData (AdelicHN.diag R S) K f) :
    (Set.range (fun x => ‖f x‖)).Finite := by
  let O := integers R S F
  obtain ⟨U,hU⟩ := shapes hpart hu hf hK false
  obtain ⟨V,hV⟩ := shapes hpart hu hf hK true
  obtain ⟨T,cover⟩ := finite_right_reps K _ hK
  let J := (↥U × ↥V) × ↥T
  let b : J → ℝ := fun z => ‖f (pair z.1.1.val z.1.2.val * z.2.val)‖
  apply ((Set.finite_range b).insert 0).subset
  rintro _ ⟨g,rfl⟩
  change ‖f g‖ ∈ _
  by_cases hz : f g = 0
  · exact Or.inl (by rw [hz,norm_zero])
  right
  obtain ⟨x,r,k,rfl⟩ := iwa g
  obtain ⟨a,c,hx⟩ := levi_split (m := m) x.property
  rw [hx,remove_radical hs a c r.property] at hz ⊢
  obtain ⟨α,hα,i,y,hy,v,hv,ea⟩ := hU _ hs a c _ k.property hz
  obtain ⟨β,hβ,j,d,hd,w,hw,ec⟩ := hV _ hs c a _ k.property hz
  obtain ⟨z,hz,t,ht,e⟩ := cover _ (Subgroup.mul_mem _ (compact_pair O hv hw) k.property)
  refine ⟨((⟨y,hy⟩,⟨d,hd⟩),⟨z,hz⟩),?_⟩
  rw [ea,ec,← pair_mul,← pair_mul,← pair_mul,mul_assoc _ (pair v w),e,
      ← mul_assoc,hs.right t ht,mul_assoc,mul_assoc,
      hs.left (pair α β) ⟨pair_mem α β,pair_rat hα hβ⟩,hs.center]

lemma cut_twist {h : G → ℤ} {lift : I → G → G} {tw : Family G} {f : G → ℂ}
    {q : ℕ} (hq : 1 < q)
    (htw : ∀ s x, tw f s x = tw f 0 x * ((q : ℂ) ^ (-s)) ^ h x)
    (val : (Set.range fun x => ‖f x‖).Finite)
    (base : ∀ x, tw f (-((m : ℂ)/2)) x = f x)
    (summ : ∀ x, Summable (fun i => tw f ((m : ℂ)/2+1) (lift i x))) (x : G) (b : ℤ) :
    {i | tw f 0 (lift i x) ≠ 0 ∧ h (lift i x) ≤ b}.Finite := by
  let u := (q : ℂ) ^ (-(-((m : ℂ)/2)))
  let v := (q : ℂ) ^ (-((m : ℂ)/2+1))
  have hp : (0 : ℝ) < q := by exact_mod_cast Nat.zero_lt_one.trans hq
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_one.trans hq).ne'
  have hu : u ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hq')
  have hv : v ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hq')
  have hnorm : ‖v/u‖ ≤ 1 := by
    rw [norm_div,div_le_one (norm_pos_iff.mpr hu)]
    unfold u v
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp,
      Complex.norm_cpow_eq_rpow_re_of_pos hp]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq.le)
    simp only [Complex.neg_re,Complex.add_re,Complex.div_ofNat_re,Complex.natCast_re,Complex.one_re]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have he (a : G) : f a = tw f 0 a * u ^ h a := (base a).symm.trans (htw _ a)
  have hs : Summable fun i => f (lift i x) * (v/u) ^ h (lift i x) := by
    apply (summ x).congr
    intro i
    rw [htw,he,div_zpow,mul_assoc,mul_div_cancel₀ _ (zpow_ne_zero _ hu)]
  have val' : (Set.range fun i => ‖f (lift i x)‖).Finite :=
    val.subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,rfl⟩)
  apply (finite_cut (div_ne_zero hv hu) hnorm val' hs b).subset
  rintro i ⟨hn,hb⟩
  exact ⟨by rw [he]; exact mul_ne_zero hn (zpow_ne_zero _ hu),hb⟩

end GlobalEis