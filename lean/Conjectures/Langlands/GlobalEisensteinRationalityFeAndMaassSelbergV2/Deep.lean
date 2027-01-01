import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Coordinates

namespace GlobalSeries
open Matrix AdelicHN IsDedekindDomain
open scoped Matrix
noncomputable section
variable {A : Type} [CommRing A] {m : ℕ}

def deepCover (Γ K : Subgroup (Big m A)) (h : Big m A → ℤ) : Prop :=
  ∀ b : ℤ, ∃ T : Finset (Big m A), ∀ g, (∃ γ ∈ Γ, ∃ z : Aˣ, ∃ y ∈ T, ∃ k ∈ K,
    g = γ * central (m+m) z * y * k) ∨
    ∃ γ ∈ Γ, ∃ r, 1 ≤ r ∧ r < m+m ∧ contracted Γ K (radical A (m+m) r) (γ*g) ∧
      (r = m → h (γ*g) < b)

variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [Finite (HeightOneSpectrum S)]
  {v : HeightOneSpectrum R → ℕ} {w : HeightOneSpectrum S → ℕ}
  {h : Big m (Adele R S F) → ℤ}

/- A contracted middle gap can be forced as far down the height scale as desired.
Gaps of all other sizes lead to the other proper parabolic radicals. -/
set_option maxHeartbeats 1200000 in
theorem deep_cover [NeZero m] [Infinite F] (hd : 0 < delta w)
    (hc : coordinates v w h)
    (hpart : partProperty R S F) {u : (Adele R S F)ˣ} (hu : uniformScale u)
    {D : Big m (Adele R S F) → Space F (m+m) → ℤ} (hf : frameProperty (m+m) u D)
    {K : Subgroup (Big m (Adele R S F))}
    (hK : (K.subgroupOf (compactGroup (integers R S F) (m+m))).FiniteIndex) :
    deepCover (rationals (AdelicHN.diag R S) (m+m)) K h := by
  classical
  intro b
  let O := integers R S F
  let φ : F →+* Adele R S F := AdelicHN.diag R S
  obtain ⟨T,a,C,_,cov⟩ := hf
  obtain ⟨c,hc0,kill⟩ := contract_finite O φ ad_denominators ad_units (scale_approx hpart hu) K hK T
  obtain ⟨t,ht⟩ := (T.finite_toSet.image h).bddAbove
  let d := max c (t-b)
  have hd0 : 0 ≤ d := hc0.trans (le_max_left _ _)
  let W := (finite_window (m+m) 0 ((↑(m+m) : ℤ)*d)).toFinset
  obtain ⟨U,cover⟩ := finite_right_reps K _ hK
  let Z := ((W ×ˢ T) ×ˢ U).image (fun p => scaleDiag u p.1.1 * p.1.2 * p.2)
  refine ⟨Z,fun g => ?_⟩
  obtain ⟨l,hl,_,_,γ,hγ,y,hy,k,hk,rfl⟩ := cov g
  by_cases e : ∃ r, gapAt l r d
  · obtain ⟨r,hr⟩ := e
    have hrc : gapAt l r c :=
      ⟨hr.1,hr.2.1,fun i j hi hj => lt_of_le_of_lt (le_max_left _ _) (hr.2.2 i j hi hj)⟩
    right
    refine ⟨γ⁻¹,Subgroup.inv_mem _ hγ,r,hr.1,hr.2.1,?_⟩
    rw [← mul_assoc,← mul_assoc,inv_mul_cancel_left]
    refine ⟨kill _ _ hrc _ hy _ hk,?_⟩
    intro hrm
    subst r
    rw [hc.right _ hk,hc.scale hu]
    have hp (i : Fin m) : d < l (hi i) - l (lo i) :=
      hr.2.2 (lo i) (hi i) i.isLt (Nat.le_add_right _ _)
    have hs : l (hi (0 : Fin m)) - l (lo 0) ≤ ∑ i : Fin m, (l (hi i) - l (lo i)) :=
      Finset.single_le_sum (f := fun i : Fin m => l (hi i) - l (lo i))
        (fun i _ => hd0.trans (hp i).le) (Finset.mem_univ _)
    have hh : d < delta w * ∑ i : Fin m, (l (hi i) - l (lo i)) :=
      ((hp 0).trans_le hs).trans_le (le_mul_of_one_le_left
        ((hd0.trans (hp 0).le).trans hs) (by omega))
    have hy' : h y ≤ t := ht ⟨y,hy,rfl⟩
    unfold d at hh
    omega
  · left
    have he : (fun i => l i - l 0) ∈ W := by
      simpa only [W,Set.Finite.mem_toFinset] using small_spread l hl hd0 e
    obtain ⟨z,hz,h',hh,ek⟩ := cover k hk
    refine ⟨γ,hγ,u ^ (l 0),_,Finset.mem_image.mpr
      ⟨((_,y),z),Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨he,hy⟩,hz⟩,rfl⟩,h',hh,?_⟩
    rw [scale_mod_center u l,ek]
    simp only [central,mul_assoc]

end
end GlobalSeries