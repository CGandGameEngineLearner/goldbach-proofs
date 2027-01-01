import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Averages

namespace GlobalSeries
open AdelicHN IsDedekindDomain
open Matrix hiding mul_inv_rev
open scoped Matrix
noncomputable section
variable {A : Type} [CommRing A] {m : ℕ}

lemma levi_clean {O : Subring A} {a b : H m A} {u v : Big m A}
    (hu : u ∈ radical A (m+m) m) (hv : v ∈ radical A (m+m) m)
    (hc : u * pair a b * v ∈ compactGroup O (m+m)) : clean O a.val ∧ clean O b.val := by
  obtain ⟨X,hX⟩ := unipotent hu
  obtain ⟨Y,hY⟩ := unipotent hv
  have h := ((mem_compact O _).mp hc).1
  rw [Units.val_mul,Units.val_mul,hX,hY] at h
  change clean O (block 1 X 0 1 * block a.val 0 0 b.val * block 1 Y 0 1) at h
  rw [block_mul,block_mul] at h
  constructor
  · intro i j
    simpa only [bll,one_mul,mul_one,zero_mul,mul_zero,add_zero] using h (lo i) (lo j)
  · intro i j
    simpa only [bhh,one_mul,mul_one,zero_mul,mul_zero,zero_add,add_zero] using h (hi i) (hi j)

lemma levi_compact {O : Subring A} {a b : H m A} {u v : Big m A}
    (hu : u ∈ radical A (m+m) m) (hv : v ∈ radical A (m+m) m)
    (hc : u * pair a b * v ∈ compactGroup O (m+m)) :
    a ∈ compactGroup O m ∧ b ∈ compactGroup O m := by
  have hc' := Subgroup.inv_mem _ hc
  rw [mul_inv_rev,mul_inv_rev,← mul_assoc,show (pair a b)⁻¹ = pair a⁻¹ b⁻¹ from Units.ext rfl] at hc'
  obtain ⟨ha,hb⟩ := levi_clean hu hv hc
  obtain ⟨ha',hb'⟩ := levi_clean (Subgroup.inv_mem _ hv) (Subgroup.inv_mem _ hu) hc'
  exact ⟨(mem_compact O a).mpr ⟨ha,ha'⟩,(mem_compact O b).mpr ⟨hb,hb'⟩⟩

lemma compare_levi {O : Subring A} {a b c d : H m A} {u v k l : Big m A}
    (hu : u ∈ radical A (m+m) m) (hv : v ∈ radical A (m+m) m)
    (hk : k ∈ compactGroup O (m+m)) (hl : l ∈ compactGroup O (m+m))
    (e : pair a b * u * k = pair c d * v * l) :
    a⁻¹*c ∈ compactGroup O m ∧ b⁻¹*d ∈ compactGroup O m := by
  apply levi_compact (Subgroup.inv_mem _ hu) hv
  rw [← pair_mul,show pair a⁻¹ b⁻¹ = (pair a b)⁻¹ from Units.ext rfl]
  rw [show u⁻¹ * ((pair a b)⁻¹ * pair c d) * v = k * l⁻¹ by
    apply (mul_inv_eq_iff_eq_mul).mp
    rw [inv_inv,mul_assoc,mul_assoc,mul_assoc,← mul_assoc (pair c d),← e]
    group]
  exact Subgroup.mul_mem _ hk (Subgroup.inv_mem _ hl)

lemma scale_pair (u : Aˣ) (l : Fin (m+m) → ℤ) :
    scaleDiag u l =
      pair (scaleDiag u (fun i => l (lo i))) (scaleDiag u (fun i => l (hi i))) := by
  apply Units.ext
  change Matrix.diagonal (fun i => (u ^ l i).val) =
    block (Matrix.diagonal (fun i => (u ^ l (lo i)).val)) 0 0
      (Matrix.diagonal (fun i => (u ^ l (hi i)).val))
  ext i j
  rcases cases_fin i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases cases_fin j with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [bll]; simp [lo,Matrix.diagonal_apply]
  · rw [blh,Matrix.diagonal_apply,ite_eq_right (by simp only [lo,hi,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]; omega)]
    rfl
  · rw [bhl,Matrix.diagonal_apply,ite_eq_right (by simp only [lo,hi,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]; omega)]
    rfl
  · rw [bhh]; simp [hi,Matrix.diagonal_apply]

variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [Finite (HeightOneSpectrum S)]
  {v : HeightOneSpectrum R → ℕ} {w : HeightOneSpectrum S → ℕ}

def coordinates (v : HeightOneSpectrum R → ℕ) (w : HeightOneSpectrum S → ℕ)
    (h : Big m (Adele R S F) → ℤ) := ∀ g, ∃ a b : H m (Adele R S F),
    ∃ x ∈ radical (Adele R S F) (m+m) m, ∃ k ∈ compactGroup (integers R S F) (m+m),
      g = pair a b * x * k ∧ h g = volumeDeg v w b - volumeDeg v w a

variable {h : Big m (Adele R S F) → ℤ}

lemma coordinates.value (hc : coordinates v w h)
    (a b : H m (Adele R S F)) {x k : Big m (Adele R S F)}
    (hx : x ∈ radical (Adele R S F) (m+m) m)
    (hk : k ∈ compactGroup (integers R S F) (m+m)) :
    h (pair a b * x * k) = volumeDeg v w b - volumeDeg v w a := by
  obtain ⟨c,d,y,hy,l,hl,e,eh⟩ := hc (pair a b * x * k)
  obtain ⟨ha,hb⟩ := compare_levi hx hy hk hl e
  have ea := volume_unit v w ha
  have eb := volume_unit v w hb
  have aux (g : H m (Adele R S F)) :
      volumeDeg v w g⁻¹ + volumeDeg v w g = 0 := by
    rw [← volume_mul,inv_mul_cancel]
    exact volume_unit _ _ (Subgroup.one_mem _)
  rw [volume_mul] at ea eb
  have := aux a
  have := aux b
  omega

lemma coordinates.act (hc : coordinates v w h)
    (a b : H m (Adele R S F)) (g : Big m (Adele R S F)) :
    h (pair a b * g) = h g + (volumeDeg v w b - volumeDeg v w a) := by
  obtain ⟨c,d,y,hy,l,hl,e,eh⟩ := hc g
  rw [eh,e,← mul_assoc,← mul_assoc,pair_mul,hc.value _ _ hy hl,volume_mul,volume_mul]
  omega

lemma coordinates.right (hc : coordinates v w h) (g : Big m (Adele R S F))
    {k : Big m (Adele R S F)} (hk : k ∈ compactGroup (integers R S F) (m+m)) :
    h (g*k) = h g := by
  obtain ⟨c,d,y,hy,l,hl,e,eh⟩ := hc g
  rw [eh,e,mul_assoc,hc.value _ _ hy (Subgroup.mul_mem _ hl hk)]

lemma coordinates.scale (hc : coordinates v w h)
    {u : (Adele R S F)ˣ} (hu : uniformScale u) (l : Fin (m+m) → ℤ)
    (g : Big m (Adele R S F)) :
    h (scaleDiag u l * g) = h g - delta w * ∑ i : Fin m, (l (hi i) - l (lo i)) := by
  rw [scale_pair,hc.act,volume_scale _ _ hu,volume_scale _ _ hu,Finset.sum_sub_distrib]
  ring

end
end GlobalSeries