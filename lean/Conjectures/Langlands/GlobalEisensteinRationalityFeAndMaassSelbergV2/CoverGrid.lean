import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Area

namespace Packet.Cuspidal
open GlobalEis GlobalSeries AdelicHN IsDedekindDomain
open scoped Classical
noncomputable section
variable {A F : Type} [CommRing A] [Field F] {m : ℕ} {φ : F →+* A}

lemma remove_n {K : Subgroup (Big m A)} {u : Big m A} (hu : u ∈ mid A m)
    (a b : H m A) (k : Big m A) : related φ K (pair a b * u * k) (pair a b*k) := by
  apply (rel_iff ..).mpr
  refine ⟨1,Subgroup.one_mem _,_,pair_conj a b hu,1,Subgroup.one_mem _,?_⟩
  group

lemma reduce_blocks {K : Subgroup (Big m A)} {α β : H m A} {k z t : Big m A}
    (ha : α ∈ rationals φ m) (hb : β ∈ rationals φ m)
    (a b c d : H m A) (ht : t ∈ K) (e : pair c d*k = z*t) :
    related φ K (pair (α*a*c) (β*b*d) * k) (pair a b * z) := by
  apply (rel_iff ..).mpr
  refine ⟨(pair α β)⁻¹,Subgroup.inv_mem _ ⟨levi_le (pair_mem α β),pair_rat ha hb⟩,
    1,Subgroup.one_mem _,t,ht,?_⟩
  rw [← pair_mul,← pair_mul,mul_assoc _ (pair c d),e,one_mul]
  group

lemma parameters (c v h a b x y i j : ℤ) (hc : 0 < c)
    (ea : a = x - c*i) (eb : b = y - c*j) (ev : v = a+b) (eh : h = b-a) :
    (2*x - v + h) / (2*c) = i ∧ (2*y - v - h) / (2*c) = j := by
  have hn : 2*c ≠ 0 := by omega
  rw [show 2*x - v + h = 2*c*i by rw [ev,eh,ea]; ring,
    show 2*y - v - h = 2*c*j by rw [ev,eh,eb]; ring,
    Int.mul_ediv_cancel_left _ hn, Int.mul_ediv_cancel_left _ hn]
  exact ⟨rfl,rfl⟩

variable {R S : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [Finite (HeightOneSpectrum S)] {v : HeightOneSpectrum R → ℕ} {w : HeightOneSpectrum S → ℕ}
  {u : (Adele R S F)ˣ} {K : Subgroup (Big m (Adele R S F))}
  {U : Bool → Submodule ℂ (Big m (Adele R S F) → ℂ)} {h : Big m (Adele R S F) → ℤ}

set_option maxHeartbeats 1500000 in
theorem degreeGrid [NeZero m] [Infinite F] (hp : ProductFormula v w F) (hu : uniformScale u)
    (hd : 0 < delta w) (hm : 1 ≤ m) (hk : K ≤ compactGroup (integers R S F) (m+m))
    (hK : (K.subgroupOf (compactGroup (integers R S F) (m+m))).FiniteIndex)
    (hc : coordinates v w h) (hpart : partProperty R S F)
    {D : H m (Adele R S F) → Space F m → ℤ} (hf : frameProperty m u D)
    (s : Scale h U) (sec : ∀ e f, f ∈ U e → SectionData (AdelicHN.diag R S) K f) :
    Grid (degreeBand hp hu hd hm hk) s := by
  let O := integers R S F
  obtain ⟨X,hX⟩ := shapes hpart hu hf hK false
  obtain ⟨Y,hY⟩ := shapes hpart hu hf hK true
  obtain ⟨T,cover⟩ := finite_right_reps K _ hK
  let c : ℤ := delta w * m
  have hc' : 0 < c := mul_pos hd (by exact_mod_cast hm)
  let W := Finset.Ico (0:ℤ) (2 * delta w * m) ×ˢ Finset.Ico (0:ℤ) (s.d:ℤ)
  let Z := ((X ×ˢ Y) ×ˢ T) ×ˢ W
  let center := fun (a : H m (Adele R S F)) (d i : ℤ) =>
    central m (u ^ ((2*volumeDeg v w a - d + i) / (2*c))) * a
  refine ⟨Z.image (fun z => pair (center z.1.1.1 z.2.1 z.2.2)
      (center z.1.1.2 z.2.1 (-z.2.2)) * z.1.2),?_⟩
  rintro g ⟨e,f,hf,hn⟩ hg hl hh
  have hs := sec e f hf
  obtain ⟨a,b,r,hr,k,hk',eg,eh⟩ := hc g
  rw [eg,remove_radical hs a b hr] at hn
  obtain ⟨α,hα,i,x,hx,p,hp',ea⟩ := hX _ hs a b _ hk' hn
  obtain ⟨β,hβ,j,y,hy,q,hq',eb⟩ := hY _ hs b a _ hk' hn
  obtain ⟨z,hz,t,ht,et⟩ := cover _ (Subgroup.mul_mem _ (compact_pair O hp' hq') hk')
  have ev : volumeDeg v w g = volumeDeg v w a + volumeDeg v w b := by
    rw [eg,volume_mul,volume_unit _ _ hk',volume_mul,uni_degree _ _ hr,pair_degree,add_zero,add_zero]
  have ea' : volumeDeg v w a = volumeDeg v w x - c*i := by
    rw [ea]
    exact degree_shape hp hu hα hp' i
  have eb' : volumeDeg v w b = volumeDeg v w y - c*j := by
    rw [eb]
    exact degree_shape hp hu hβ hq' j
  obtain ⟨hi,hj⟩ := parameters _ _ _ _ _ _ _ _ _ hc' ea' eb' ev eh
  refine ⟨_,Finset.mem_image.mpr ⟨(((x,y),z),(volumeDeg v w g,h g)),Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hz⟩,Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr hg,Finset.mem_Ico.mpr ⟨hl,hh⟩⟩⟩,rfl⟩,?_⟩
  simp only [center,hi,← sub_eq_add_neg,hj]
  apply rel_trans (y := pair a b*k) (by rw [eg]; exact remove_n hr _ _ _)
  rw [ea,eb,mul_assoc α,mul_assoc β]
  exact reduce_blocks hα hβ _ _ _ _ ht et

end
end Packet.Cuspidal