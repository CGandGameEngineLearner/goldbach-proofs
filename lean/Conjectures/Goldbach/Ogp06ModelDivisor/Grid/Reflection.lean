import Conjectures.Goldbach.Ogp06ModelDivisor.Grid.Range

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k p q d L b c u v r w : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {T X Y Z l J B : ℝ}


lemma mass_shift (k : ℕ) (a : ℕ → ℂ) (p : ℕ) (x : ℝ) (z : ℤ) :
    mass k a p (x+z) = mass k a p x := by simp only [mass,diag_shift]

lemma wave_real (k : ℕ) (a : ℕ → ℂ) (X x : ℝ) :
    conj (wave k a X (-x)) = wave k a X x := pull_one k a X x

lemma mass_real (f : Form N k χ a) (hd : 0 < d) (c : ℕ) :
    conj (mass k a 1 (-(c/d))) = mass k a 1 (c/d) := by
  refine tendsto_nhds_unique ?_ (to_wave f hd c)
  exact (conj_limit (to_negative f one_pos (Nat.coprime_one_left _) hd
    (Nat.coprime_one_left _) c)).congr' (Eventually.of_forall fun X => wave_real k a X (c/d))

lemma reflect_minus (f : Form N k χ a) (hp : 0 < p) (hc : p.Coprime N)
    (hd : 0 < d) (hpd : p.Coprime d) (c : ℕ) :
    mass k a p (-(p*(c/d))) = χ p * conj (mass k a p (c/d)) := by
  have h := reciprocity f hp hc hd hpd (c*(d-1))
  have h₁ : (↑(c*(d-1)*p:ℕ):ℝ)/d = -(p*(c/d)) + ↑((p:ℤ)*c) := by
    rw [Nat.cast_mul,mul_div_right_comm,neg_residue hd]
    push_cast
    ring
  have h₂ : -((↑(c*(d-1):ℕ):ℝ)/d) = c/d + ↑(-(c:ℤ)) := by
    rw [neg_residue hd];push_cast;ring
  rwa [h₁,h₂,mass_shift,mass_shift] at h

lemma char_cancel (χ : DirichletCharacter ℂ N) (hc : p.Coprime N) :
    χ p * conj (χ p) = 1 := by
  have h := Grid.character_unit χ hc
  rw [Complex.norm_conj] at h
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one]

theorem hecke_mass (f : Form N k χ a) (hp : p.Prime) (hc : p.Coprime N)
    (hd : 0 < d) (hpd : p.Coprime d) (c : ℕ) :
    a p*mass k a 1 (c/d) = (root k p:ℂ)*(1+1/(p:ℂ))*mass k a p (c/d) := by
  have hp0 := hp.pos
  have hX : Tendsto (fun X : ℝ => X/p) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have hn : Tendsto (fun X => diag k a p (X/p) (-(p*(c/d)))) atTop
      (𝓝 (χ p * conj (mass k a p (c/d)))) := by
    rw [← reflect_minus f hp0 hc hd hpd]
    have h : (p:ℝ)*(c/d) = ↑(c*p:ℕ)/d := by push_cast;ring
    rw [h]
    exact (to_negative f hp0 hc hd hpd (c*p)).comp hX
  have h₁ := (to_wave f hd c).const_mul (a p)
  have h₂ := ((to_mass f hp0 hc hd hpd c).add
    ((conj_limit hn).const_mul (χ p/(p:ℂ)))).const_mul (root k p:ℂ)
  have he := tendsto_nhds_unique_of_eventuallyEq h₁ h₂
    ((eventually_gt_atTop 0).mono fun X hx => hecke_sum f hp hx (c/d))
  rw [he,map_mul,starRingEnd_self_apply,div_mul_eq_mul_div,← mul_assoc (χ p),char_cancel χ hc]
  ring

theorem with_prime (f : Form N k χ a) (hp : p.Prime) (hc : p.Coprime N)
    (hd : 0 < d) (hpd : p.Coprime d) (c : ℕ) :
    a p * mass k a 1 (↑(c*p:ℕ)/d) = χ p * conj (a p) * mass k a 1 (c/d) := by
  have h := hecke_mass f hp hc hd hpd (c*(d-1))
  rw [neg_residue hd,mass_shift,mass_shift] at h
  have hh := congrArg (starRingEnd ℂ) h
  simp only [map_mul,map_add,map_div₀,map_one,map_natCast,Complex.conj_ofReal,
    mass_real f hd] at hh
  rw [hecke_mass f hp hc hd hpd,reciprocity f hp.pos hc hd hpd,mul_assoc (χ p),hh]
  ring

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k p q d L b c u v r w : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {T X Y Z l J B : ℝ}


lemma wave_null (k : ℕ) (a : ℕ → ℂ) (X : ℝ) :
    wave k a X 0 = ((∑' n, (dataAt k a X).w n : ℝ):ℂ) := by
  rw [wave_one,Complex.ofReal_tsum]
  simp [tone]

lemma wave_pos (f : Wave N k a) : ∃ c : ℝ, 0 < c ∧ ∀ X : ℝ, 1 ≤ X →
    c ≤ ‖wave k a X 0‖ := by
  obtain ⟨c,hc,h⟩ := f.lineLower
  refine ⟨c,hc,fun X hx => ?_⟩
  have hx' := zero_lt_one.trans_le hx
  have hy : 0 < X⁻¹ := by positivity
  have he := h _ hy (inv_le_one_of_one_le₀ hx)
  rw [inv_pow,div_inv_eq_mul] at he
  rw [wave_null,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  simp_rw [weight_eq k a hx',div_eq_mul_inv (4*π*_) X]
  rw [tsum_div_const,le_div_iff₀ (by positivity)]
  exact he.trans_eq (f.parseval _ hy).tsum_eq.symm

theorem mass_ne (f : Form N k χ a) : mass k a 1 0 ≠ 0 := by
  have h := to_wave f (d:=1) one_pos 0
  simp only [Nat.cast_zero,zero_div] at h
  obtain ⟨c,hc,hc'⟩ := wave_pos f.wave
  exact norm_pos_iff.mp (hc.trans_le (ge_of_tendsto h.norm
    ((eventually_ge_atTop 1).mono fun X hx => hc' X hx)))

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k p q d L b c u v r w : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {T X Y Z l J B : ℝ}


def CM (a : ℕ → ℂ) := ∃ q : ℕ, 1 ≤ q ∧ ∃ ψ : DirichletCharacter ℂ q, ψ ≠ 1 ∧
  ψ^2 = 1 ∧ ∃ M : ℕ, ∀ p : ℕ, M ≤ p → Nat.Prime p → a p * ψ p = a p

lemma self_dual (f : Form N k χ a) (hp : p.Prime) (hc : p.Coprime N) :
    a p = χ p * conj (a p) := by
  have h := with_prime f hp hc one_pos (Nat.coprime_one_right _) 0
  simp only [zero_mul,Nat.cast_zero,zero_div] at h
  exact mul_right_cancel₀ (mass_ne f) h

lemma prime_mass (f : Form N k χ a) (hp : p.Prime) (hc : p.Coprime N) (ha : a p ≠ 0)
    (hd : 0 < d) (hpd : p.Coprime d) (c : ℕ) :
    mass k a 1 (↑(c*p:ℕ)/d) = mass k a 1 (c/d) := by
  have h := with_prime f hp hc hd hpd c
  rw [← self_dual f hp hc] at h
  exact mul_left_cancel₀ ha h

def inertia (F : ZMod d → ℂ) : Subgroup (ZMod d)ˣ where
  carrier := {u | ∀ z : ZMod d, F (z * ↑u) = F z}
  one_mem' := by simp
  mul_mem' := by
    intro u v hu hv
    change ∀ z : ZMod d, F (z * ↑(u*v)) = F z
    intro z
    rw [Units.val_mul,← mul_assoc,hv _,hu _]
  inv_mem' := by
    intro u hu
    change ∀ z : ZMod d, F (z * ↑u⁻¹) = F z
    intro z
    exact (hu (z*↑u⁻¹)).symm.trans (by rw [mul_assoc,Units.inv_mul,mul_one])

theorem no_obstruction (ha : ¬ CM a) (hd : 0 < d) (H : Subgroup (ZMod d)ˣ)
    (h₂ : ∀ u : (ZMod d)ˣ, u^2 ∈ H) (A : ℕ)
    (hp : ∀ p : ℕ, A ≤ p → p.Prime → a p ≠ 0 → ∃ u ∈ H, (u:ZMod d) = p)
    (w : (ZMod d)ˣ) : w ∈ H := by
  let : NeZero d := ⟨hd.ne'⟩
  by_contra hn
  have hw : (QuotientGroup.mk' H) w ≠ 1 := by
    rw [QuotientGroup.mk'_apply,Ne,QuotientGroup.eq_one_iff]
    exact hn
  letI : NeZero (Monoid.exponent ((ZMod d)ˣ ⧸ H)) := ⟨Monoid.exponent_ne_zero_of_finite (G:=((ZMod d)ˣ ⧸ H))⟩
  obtain ⟨φ,hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ hw
  let K := φ.comp (QuotientGroup.mk' H)
  let ψ : DirichletCharacter ℂ d := MulChar.ofUnitHom K
  have hK (u : (ZMod d)ˣ) (hu : u ∈ H) : K u = 1 := by
    rw [MonoidHom.comp_apply,QuotientGroup.mk'_apply,(QuotientGroup.eq_one_iff _).mpr hu,map_one]
  have he (u : (ZMod d)ˣ) : ψ u = ↑(K u) := MulChar.ofUnitHom_coe K u
  refine ha ⟨d,hd,ψ,?_,?_,A,?_⟩
  · intro h
    apply hφ
    apply Units.ext
    change (K w:ℂ) = 1
    rw [← he,h,MulChar.one_apply_coe]
  · apply MulChar.ext
    intro u
    rw [MulChar.pow_apply' _ (by decide : 2 ≠ 0),he,← Units.val_pow_eq_pow_val,← map_pow,
      hK _ (h₂ u),Units.val_one,MulChar.one_apply_coe]
  intro p hA hprime
  by_cases hz : a p = 0
  · rw [hz,zero_mul]
  obtain ⟨u,hu,heq⟩ := hp p hA hprime hz
  rw [← heq,he,hK u hu,Units.val_one,mul_one]

end OGP.Model
end
end

section
noncomputable section
open Finset Filter OGP.Grid OGP.Gain.Pairs
open scoped Real ComplexConjugate Classical Topology
namespace OGP.Model

variable {N k p q d L b c u v r w : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {T X Y Z l J B : ℝ}


def orbit (k : ℕ) (a : ℕ → ℂ) (d : ℕ) (z : ZMod d) := mass k a 1 (z.val/d)

lemma orbit_cast (k : ℕ) (a : ℕ → ℂ) (hd : 0 < d) (c : ℕ) :
    orbit k a d c = mass k a 1 (c/d) := by
  let : NeZero d := ⟨hd.ne'⟩
  exact mass_eq k a 1 hd ((ZMod.natCast_eq_natCast_iff _ _ _).mp (ZMod.natCast_zmod_val _))

lemma lift (hN : 0 < N) (hd : 0 < d) (u : (ZMod d)ˣ) :
    ∃ r : ℕ, r.Coprime (N*d) ∧ (r:ZMod d) = u := by
  let : NeZero (N*d) := ⟨(Nat.mul_pos hN hd).ne'⟩
  obtain ⟨z,rfl⟩ := ZMod.unitsMap_surjective (dvd_mul_left d N) u
  refine ⟨(z:ZMod (N*d)).val,?_,?_⟩
  · rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    exact Units.isUnit z
  rw [ZMod.unitsMap_val,← ZMod.cast_natCast (dvd_mul_left d N),ZMod.natCast_zmod_val]

theorem orbit_mul (f : Form N k χ a) (ha : ¬ CM a) (hd : 0 < d)
    (u : (ZMod d)ˣ) (z : ZMod d) :
    orbit k a d (z*↑u) = orbit k a d z := by
  let : NeZero d := ⟨hd.ne'⟩
  suffices u ∈ inertia (orbit k a d) from this z
  refine no_obstruction ha hd _ ?_ (N+d+1) ?_ u
  · intro v
    obtain ⟨r,hr,hv⟩ := lift f.level hd v
    change ∀ z : ZMod d, orbit k a d (z * ↑(v^2)) = orbit k a d z
    intro z
    obtain ⟨c,_,_,rfl⟩ := small_unit hd z
    rw [sq,Units.val_mul,← hv,← mul_assoc,← Nat.cast_mul,← Nat.cast_mul,
      orbit_cast k a hd,orbit_cast k a hd]
    exact square_mass f hd hr c
  intro p hA hp hp'
  have hc := MaassReduction.Harcos.Crt.prime_coprime hp f.level (by omega)
  have hpd := MaassReduction.Harcos.Crt.prime_coprime hp hd (by omega)
  refine ⟨ZMod.unitOfCoprime p hpd,?_,ZMod.coe_unitOfCoprime _ _⟩
  change ∀ z : ZMod d, orbit k a d (z * ↑(ZMod.unitOfCoprime p hpd)) = orbit k a d z
  intro z
  obtain ⟨c,_,_,rfl⟩ := small_unit hd z
  rw [ZMod.coe_unitOfCoprime,← Nat.cast_mul,orbit_cast k a hd,orbit_cast k a hd]
  exact prime_mass f hp hc hp' hd hpd c

theorem mass_mul (f : Form N k χ a) (ha : ¬ CM a) (hd : 0 < d)
    (hu : u.Coprime d) (c : ℕ) :
    mass k a 1 (↑(c*u:ℕ)/d) = mass k a 1 (c/d) := by
  have h := orbit_mul f ha hd (ZMod.unitOfCoprime u hu) c
  rwa [ZMod.coe_unitOfCoprime,← Nat.cast_mul,orbit_cast k a hd,orbit_cast k a hd] at h

end OGP.Model
end
end
