import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup009

-- Shift
noncomputable section
namespace DM
open OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def Rule (n k : ℕ) (μ : ℤ → ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ u v w d : ℤ, u*d-v*w=1 → (n:ℤ) ∣ w → ∀ z : ℂ, 0 < z.im →
    F ((u*z+v)/(w*z+d)) = μ d * (w*z+d)^k * F z

def neb {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℤ) := χ (d:ZMod N)

variable {N q k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
  {u v w d r D : ℤ} {z : ℂ}

lemma form_rule (f : Form N k χ a) : Rule N k (neb χ) (series a) := f.modular

lemma raw_ne (he : u*d-v*w = 1) (hz : 0 < z.im) : (w:ℂ)*z + d ≠ 0 := by
  let g : SL := ⟨!![u,v;w,d],by simp [Matrix.det_fin_two,he]⟩
  have h := UpperHalfPlane.denom_ne_zero g (⟨z,hz⟩ : ℍ)
  rw [ModularGroup.denom_apply] at h
  exact h

lemma raw_pos (he : u*d-v*w = 1) (hz : 0 < z.im) :
    0 < (((u:ℂ)*z+v)/(w*z+d)).im := by
  let g : SL := ⟨!![u,v;w,d],by simp [Matrix.det_fin_two,he]⟩
  have h := (g • (⟨z,hz⟩ : ℍ) : ℍ).im_pos
  rw [← UpperHalfPlane.coe_im,image_eq,ModularGroup.denom_apply] at h
  exact h

lemma mult_residue (he : u*d-v*w = 1) (hw : (q:ℤ) ∣ w)
    {m : ℕ} (hm : (m:ZMod q) = (d:ZMod q)^2) : (q:ℤ) ∣ d-u*m := by
  have he' := congrArg (Int.cast (R := ZMod q)) he
  push_cast at he'
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd w q).mpr hw,mul_zero,sub_zero] at he'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    hm,sq,← mul_assoc,he',one_mul,sub_self]

lemma shifted_action [NeZero q] (f : Form N k χ a)
    (he : u*d-v*w = 1) (hw : w = (q:ℤ)^2*D) (hd : (N:ℤ) ∣ D)
    {m : ℕ} (hr : d-u*m = q*r) (j : ℕ) (hz : 0 < z.im) :
    series a (freq q 1 j + ((u:ℂ)*z+v)/(w*z+d)) =
      neb χ d * (w*z+d)^k * series a (freq q m j + z) := by
  let U := u + j*(q:ℤ)*D
  let V := v + j*r - (j:ℤ)^2*D*m
  let E := d - (q:ℤ)*D*m*j
  have hdet : U*E - V*w = 1 := by
    unfold U E V
    rw [hw] at he ⊢
    linear_combination he + (j:ℤ)*q*D*hr
  have hwN : (N:ℤ) ∣ w := hw.symm ▸ dvd_mul_of_dvd_right hd _
  have hch : neb χ E = neb χ d := by
    unfold neb
    rw [(ZMod.intCast_eq_intCast_iff_dvd_sub E d N).mpr
      (by rw [show d-E = (q:ℤ)*D*m*j by unfold E;ring]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _)]
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hw' : (w:ℂ) = (q:ℂ)^2*D := by exact_mod_cast hw
  have hr' : (d:ℂ)-u*m = q*r := by exact_mod_cast hr
  have he1 : (w:ℂ)*(freq q m j + z)+E = (w:ℂ)*z+d := by
    rw [hw']
    unfold E freq
    push_cast
    field_simp
    ring
  have he2 : (U:ℂ)*(freq q m j+z)+V =
      (freq q 1 j:ℂ)*((w:ℂ)*z+d) + ((u:ℂ)*z+v) := by
    rw [hw']
    unfold U V freq
    push_cast
    field_simp
    linear_combination -(j:ℂ)*hr'
  have h := form_rule f _ _ _ _ hdet hwN (freq q m j + z) (by simpa using hz)
  rw [hch,he1,he2,add_div,mul_div_cancel_right₀ _ (raw_ne he hz)] at h
  exact h


def twistNeb (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ q) (d : ℤ) :=
  neb χ d * neb ψ d ^ 2

lemma twist_rule [NeZero q] (f : Form N k χ a) (ψ : DirichletCharacter ℂ q) :
    Rule (N*q^2) k (twistNeb χ ψ) (series (twist a ψ)) := by
  intro u v w d he hw z hz
  obtain ⟨c,hc⟩ := hw
  let D := (N:ℤ)*c
  have hw' : w = (q:ℤ)^2*D := by rw [hc]; unfold D; push_cast; ring
  let m := ((d:ZMod q)^2).val
  have hm : (m:ZMod q) = (d:ZMod q)^2 := ZMod.natCast_zmod_val _
  obtain ⟨r,hr⟩ := mult_residue he (by rw [hw']; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _) hm
  rw [twist_eq f.summ ψ (raw_pos he hz),twistNeb]
  have h : neb ψ d ^ 2 = ψ m := by rw [hm,map_pow]; rfl
  rw [h,show neb χ d * ψ m * ((w:ℂ)*z+d)^k * series (twist a ψ) z =
    neb χ d * ((w:ℂ)*z+d)^k * (ψ m * series (twist a ψ) z) by ring,
    ← twist_id f.summ ψ m hz,mul_sum]
  exact sum_congr rfl fun j _ => by
    rw [shifted_action f he hw' (dvd_mul_right _ _) hr j.val hz]
    ring

end DM
end

-- Proper
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {N q n k : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {a : ℕ → ℂ} {C : ℝ} {F : ℂ → ℂ} {μ : ℤ → ℂ}

lemma weaken {u v : ℤ} (hd : N ∣ n) (h : (u:ZMod n) = (v:ZMod n)) :
    (u:ZMod N) = (v:ZMod N) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  exact dvd_trans (by exact_mod_cast hd) h

lemma lower_zero (g : SL) (h : label n g = 1) : (n:ℤ) ∣ g 1 0 ∧ (g 1 1:ZMod n) = 1 := by
  have he : reduce n g = 1 := congrArg Subtype.val h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← reduce_apply,← reduce_apply,he]
  simp

lemma Rule.adapted (h : Rule N k μ F) (hd : N ∣ n)
    (hμ : ∀ d : ℤ, (d:ZMod N) = 1 → μ d = 1) : Adapted n k F := by
  intro g hg z
  obtain ⟨hw,h1⟩ := lower_zero g hg
  have he := g.property
  rw [Matrix.det_fin_two] at he
  have h2 : (g 1 1:ZMod N) = 1 := by
    simpa using weaken (v := 1) hd (by simpa using h1 : (g 1 1:ZMod n) = (↑(1:ℤ):ZMod n))
  rw [image_eq,top,ModularGroup.denom_apply,h _ _ _ _ he (dvd_trans
    (by exact_mod_cast hd : (N:ℤ) ∣ (n:ℤ)) hw) _ z.im_pos,hμ _ h2,one_mul]

lemma neb_one (χ : DirichletCharacter ℂ N) (d : ℤ) (hd : (d:ZMod N) = 1) :
    neb χ d = 1 := by rw [neb,hd,map_one]

lemma twistNeb_one (χ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ q)
    (d : ℤ) (hd : (d:ZMod (N*q^2)) = 1) : twistNeb χ ψ d = 1 := by
  have hd' : (d:ZMod (N*q^2)) = (↑(1:ℤ):ZMod (N*q^2)) := by simpa using hd
  have h1 : (d:ZMod N) = 1 := by simpa using weaken (dvd_mul_right _ _) hd'
  have h2 : (d:ZMod q) = 1 := by
    simpa using weaken (dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2 ≠ 0)) N) hd'
  simp [twistNeb,neb_one _ _ h1,neb_one _ _ h2]

lemma form_regular (f : Form N k χ a) (h : Moderate k C (series a)) (hd : N ∣ n) :
    Regular n k C a :=
  ⟨f.summ,h,(form_rule f).adapted hd (neb_one _)⟩

lemma twist_regular [NeZero q] (f : Form N k χ a) (h : Moderate k C (series a))
    (ψ : DirichletCharacter ℂ q) (hd : N*q^2 ∣ n) : Regular n k (q*C) (twist a ψ) :=
  ⟨Fourier.twist f.summ ψ,h.twist f.summ ψ,(twist_rule f ψ).adapted hd (twistNeb_one _ _)⟩

lemma form_bound (f : Form N k χ a) : ∃ C : ℝ, Moderate k C (series a) := by
  obtain ⟨C,hC,h⟩ := f.bound
  refine ⟨C,hC,fun z hz => ?_,h⟩
  exact f.wave.diff_series.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)

lemma Regular.mono (h : Regular n k C a) {B : ℝ} (hc : C ≤ B) : Regular n k B a :=
  ⟨h.summ,h.bound.mono hc,h.form⟩

lemma both [NeZero q] (f : Form N k χ a) (h : Moderate k C (series a)) (hd : N*q^2 ∣ n) :
    Regular n k (q*C) a :=
  form_regular f (h.mono (le_mul_of_one_le_left h.pos.le
    (show 1 ≤ (q:ℝ) by exact_mod_cast NeZero.pos q))) (dvd_trans (dvd_mul_right _ _) hd)

end DM
end

-- Dot
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

abbrev dotView (k : ℕ) (F G : ℂ → ℂ) := view k F G 0
def dot (n k : ℕ) (F G : ℂ → ℂ) := avg n (dotView k F G)

structure Nice (n k : ℕ) (F : ℂ → ℂ) : Prop where
  hol : ∃ C : ℝ, Moderate k C F
  action : Adapted n k F

variable {n k : ℕ} {C : ℝ} {F G U V : ℂ → ℂ} {a b : ℕ → ℂ} {c : ℂ}

lemma Regular.nice (h : Regular n k C a) : Nice n k (series a) :=
  ⟨⟨_,h.bound⟩,h.form⟩

lemma dot_def (k : ℕ) (F G : ℂ → ℂ) (z : ℍ) (w : ℂ) :
    dotView k F G z w = (z.im:ℂ)^k * F z * conj (G z) := by
  rw [dotView,view,zero_mul,pair_zero]

lemma Nice.scale (h : Nice n k F) (c : ℂ) : Nice n k (fun z => c * F z) := by
  obtain ⟨⟨C,h⟩,g⟩ := h
  refine ⟨⟨(1+‖c‖)*C,mul_pos (by positivity) h.pos,
    fun z hz => (h.holo z hz).const_mul c,fun z hz => ?_⟩,fun u hu z => ?_⟩
  · rw [norm_mul,mul_assoc]
    exact mul_le_mul (by linarith) (h.growth z hz) (by have := hz; positivity) (by positivity)
  · rw [g u hu]; ring

lemma common (hF : Nice n k F) (hG : Nice n k G)
    (hU : Nice n k U) (hV : Nice n k V) :
    ∃ B D, Frame n B (dotView k F G) ∧ Frame n B (dotView k U V) ∧
      Smooth n D (dotView k F G) ∧ Smooth n D (dotView k U V) := by
  obtain ⟨a,ha⟩ := hF.hol
  obtain ⟨b,hb⟩ := hG.hol
  obtain ⟨u,hu⟩ := hU.hol
  obtain ⟨v,hv⟩ := hV.hol
  let C := max (max a b) (max u v)
  have ha' := ha.mono (show a ≤ C by unfold C; exact le_max_of_le_left (le_max_left _ _))
  have hb' := hb.mono (show b ≤ C by unfold C; exact le_max_of_le_left (le_max_right _ _))
  have hu' := hu.mono (show u ≤ C by unfold C; exact le_max_of_le_right (le_max_left _ _))
  have hv' := hv.mono (show v ≤ C by unfold C; exact le_max_of_le_right (le_max_right _ _))
  have he : ‖(0:ℂ)‖ ≤ 1-(1:ℝ) := by simp
  exact ⟨_,_,pair_frame ha' hb' hF.action hG.action one_pos he,
    pair_frame hu' hv' hU.action hV.action one_pos he,
    pair_smooth ha' hb' hF.action hG.action one_pos he,
    pair_smooth hu' hv' hU.action hV.action one_pos he⟩

variable [NeZero n]

lemma dot_limit (hF : Nice n k F) (hG : Nice n k G) :
    Tendsto (axis n (dotView k F G)) (𝓝[>] (0:ℝ)) (𝓝 (dot n k F G)) := by
  obtain ⟨_,_,h,_,g,_⟩ := common hF hG hF hG
  exact h.limit g

lemma dot_scale (hF : Nice n k F) (hG : Nice n k G) (c : ℂ) :
    dot n k (fun z => c * F z) G = c * dot n k F G := by
  apply tendsto_nhds_unique (dot_limit (hF.scale c) hG)
  refine ((dot_limit hF hG).const_mul c).congr' (Eventually.of_forall fun y => ?_)
  rw [axis,axis,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [sweep,mul_sum]
  exact sum_congr rfl fun i _ => by rw [dot_def,dot_def]; ring

lemma dot_move (hF : Nice n k F) (hG : Nice n k G)
    (hU : Nice n k U) (hV : Nice n k V) (g : SL) (c : ℂ)
    (he : ∀ z : ℍ, dotView k F G (g • z) 1 = c * dotView k U V z 1) :
    dot n k F G = c * dot n k U V := by
  rw [← dot_scale hU hV]
  obtain ⟨_,_,h,h',d,d'⟩ := common hF hG (hU.scale c) hV
  have hp : pull (dotView k F G) g = dotView k (fun z => c * U z) V := by
    funext z w
    have e := he z
    rw [dot_def,dot_def] at e
    rw [pull,dot_def,dot_def,e]
    ring
  have hL := h.link g
  rw [hp] at hL
  exact (hL.avg_eq h' h d' d).symm

lemma dot_main (ha : Regular n k C a) (hb : Regular n k C b) :
    dot n k (series a) (series b) = (n:ℂ) * main k a b :=
  avg_heat ha hb (by simp : ‖(0:ℂ)‖ < 1)


omit [NeZero n] in
lemma dot_symm (g : SL) (z : ℍ) {c d : ℂ}
    (hf : F (g • z : ℍ) = c * (denom g z)^k * U z)
    (hg : G (g • z : ℍ) = d * (denom g z)^k * V z) :
    dotView k F G (g • z) 1 = (c * conj d) * dotView k U V z 1 := by
  have he : (((g • z : ℍ).im:ℂ)) * denom g z * conj (denom g z) = z.im := by
    rw [mul_assoc,Complex.mul_conj,ModularGroup.im_smul_eq_div_normSq,Complex.ofReal_div]
    exact div_mul_cancel₀ _ (by
      rw [Complex.normSq_eq_norm_sq]
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (denom_ne_zero g z)))
  rw [dot_def,dot_def,hf,hg,map_mul,map_mul,map_pow,← he,mul_pow,mul_pow]
  ring

omit [NeZero n] in
lemma Rule.apply {μ : ℤ → ℂ} (h : Rule n k μ F) (g : SL)
    (hw : (n:ℤ) ∣ g 1 0) (z : ℍ) :
    F (g • z : ℍ) = μ (g 1 1) * (denom g z)^k * F z := by
  have he := g.property
  rw [Matrix.det_fin_two] at he
  rw [image_eq,top,ModularGroup.denom_apply]
  exact h _ _ _ _ he hw _ z.im_pos

end DM
end

-- Diamond
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {q n N k : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}

lemma diamond [NeZero n] (hd : q ∣ n) (x : (ZMod q)ˣ) :
    ∃ g : SL, (n:ℤ) ∣ g 1 0 ∧ (g 1 1 : ZMod q) = x.val := by
  obtain ⟨y,hy⟩ := ZMod.unitsMap_surjective hd x
  let u := ((y⁻¹).val.val:ℤ)
  let d := (y.val.val:ℤ)
  have hd' : (d:ZMod n) = y.val := by simp [d]
  have hu' : (u:ZMod n) = (y⁻¹).val := by simp [u]
  have hz : (n:ℤ) ∣ u*d-1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_one,hd',hu',
      Units.inv_mul,sub_self]
  obtain ⟨v,hv⟩ := hz
  have h : u*d-v*n=1 := by linear_combination hv
  let g : SL := ⟨!![u,v;n,d],by simp [Matrix.det_fin_two,h]⟩
  refine ⟨g,dvd_refl _,?_⟩
  change (d:ZMod q) = _
  rw [← hy,ZMod.unitsMap_def,Units.coe_map,← hd']
  exact (map_intCast (ZMod.castHom hd (ZMod q)) d).symm

lemma conj_norm {c : ℂ} (h : ‖c‖ = 1) : c * conj c = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one]

lemma diamond_zero [NeZero q] (f : Form N k χ a) (ψ : DirichletCharacter ℂ q)
    (hψ : ψ^2 ≠ 1) : main k a (twist a ψ) = 0 := by
  let n := N*q^2
  have : NeZero n := ⟨(mul_pos f.level (pow_pos (NeZero.pos q) 2)).ne'⟩
  have hn : q ∣ n := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  obtain ⟨C,hC⟩ := form_bound f
  have ha := both f hC (n := n) (q := q) dvd_rfl
  have hb := twist_regular f hC ψ (n := n) dvd_rfl
  by_contra ne
  apply hψ
  refine MulChar.ext fun x => ?_
  obtain ⟨g,hw,hx⟩ := diamond hn x
  have hg : (N:ℤ) ∣ g 1 0 := dvd_trans (by exact_mod_cast (dvd_mul_right N (q^2))) hw
  have e := dot_move ha.nice hb.nice ha.nice hb.nice g _ (fun z =>
    dot_symm g z ((form_rule f).apply g hg z) ((twist_rule f ψ).apply g hw z))
  rw [dot_main ha hb] at e
  have ht : (n:ℂ)*main k a (twist a ψ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast NeZero.ne n) ne
  have hd : ‖neb χ (g 1 1)‖ = 1 := by
    have hd := g.property
    rw [Matrix.det_fin_two] at hd
    exact char_unit χ hd hg
  rw [twistNeb,map_mul,← mul_assoc (neb χ (g 1 1)),conj_norm hd,one_mul] at e
  have h1 := (mul_right_cancel₀ ht ((one_mul _).trans e)).symm
  rw [neb,hx] at h1
  have he := congrArg (conj : ℂ → ℂ) h1
  rw [starRingEnd_self_apply,map_one] at he
  rw [MulChar.pow_apply_coe,MulChar.one_apply_coe]
  exact he

end DM
end

-- Dilation
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

def thin (p : ℕ) (a : ℕ → ℂ) (m : ℕ) := a (p*m)
def stretch (p : ℕ) (a : ℕ → ℂ) (m : ℕ) := if p ∣ m then a (m/p) else 0

def raise (p : ℕ) (F : ℂ → ℂ) (z : ℂ) := F (p*z)
def lower (p : ℕ) (F : ℂ → ℂ) (z : ℂ) := F (z/p)

variable {p : ℕ} [NeZero p] {a : ℕ → ℂ} {z : ℂ}

lemma dil_pos (p : ℕ) [NeZero p] (hz : 0 < z.im) : 0 < ((p:ℂ)*z).im := by
  simp only [Complex.mul_im,Complex.natCast_im,Complex.natCast_re,zero_mul,add_zero]
  exact mul_pos (by exact_mod_cast NeZero.pos p) hz

lemma shr_pos (p : ℕ) [NeZero p] (hz : 0 < z.im) : 0 < (z/p).im := by
  rw [div_eq_mul_inv,mul_comm,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
  exact mul_pos (inv_pos.mpr (by exact_mod_cast NeZero.pos p)) hz

lemma stretch_eq (p : ℕ) [NeZero p] (a : ℕ → ℂ) (m : ℕ) : stretch p a (p*m) = a m := by
  simp [stretch,Nat.mul_div_cancel_left _ (NeZero.pos p)]

lemma Fourier.thin (ha : Fourier a) (p : ℕ) [NeZero p] : Fourier (DM.thin p a) := by
  intro z hz
  have h := (ha _ (shr_pos p hz)).comp_injective (mul_right_injective₀ (NeZero.ne p))
  refine h.congr fun m => ?_
  simp only [Function.comp_apply,term,DM.thin,Nat.cast_mul]
  congr 2
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp

lemma stretch_sum (ha : Fourier a) (p : ℕ) [NeZero p] (hz : 0 < z.im) :
    HasSum (term (stretch p a) z) (raise p (series a) z) := by
  refine (Function.Injective.hasSum_iff (mul_right_injective₀ (NeZero.ne p)) ?_).mp ?_
  · intro m hm
    have h : ¬p ∣ m := fun ⟨i,hi⟩ => hm ⟨i,hi.symm⟩
    simp [term,stretch,h]
  · refine (ha _ (dil_pos p hz)).hasSum.congr_fun fun m => ?_
    simp only [Function.comp_apply,term,stretch_eq,Nat.cast_mul]
    congr 2
    ring

lemma Fourier.stretch (ha : Fourier a) (p : ℕ) [NeZero p] : Fourier (DM.stretch p a) :=
  fun _ hz => (stretch_sum ha p hz).summable

lemma sum_osc (p : ℕ) [NeZero p] (m : ℕ) :
    ∑ j : ZMod p, osc m (freq p 1 j.val) = if p ∣ m then (p:ℂ) else 0 := by
  simp only [osc_freq,Nat.cast_one,mul_one]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),
    ZMod.card]
  simp only [ZMod.natCast_eq_zero_iff,apply_ite (Nat.cast : ℕ → ℂ),Nat.cast_zero]

lemma trace_thin (ha : Fourier a) (p : ℕ) [NeZero p] (hz : 0 < z.im) :
    ∑ j : ZMod p, lower p (series a) (j.val+z) = p * series (thin p a) z := by
  have h (j : ZMod p) : HasSum (term a ((j.val+z)/p)) (lower p (series a) (j.val+z)) :=
    (ha _ (shr_pos p (by simpa only [Complex.add_im,Complex.natCast_im,zero_add] using hz))).hasSum
  let A (m : ℕ) := ∑ j : ZMod p, term a ((j.val+z)/p) m
  have hs : HasSum A (∑ j : ZMod p, lower p (series a) (j.val+z)) :=
    hasSum_sum fun j _ => h j
  have e (m : ℕ) : A m = term a (z/p) m * (if p ∣ m then (p:ℂ) else 0) := by
    rw [← sum_osc,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show ((j.val:ℂ)+z)/p = freq p 1 j.val + z/p by
      rw [add_div,freq,Nat.cast_one,one_mul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast],shift_term]
  refine hs.unique ((Function.Injective.hasSum_iff (mul_right_injective₀ (NeZero.ne p)) ?_).mp ?_)
  · intro m hm
    rw [e,ite_eq_right (fun ⟨i,hi⟩ => hm ⟨i,hi.symm⟩),mul_zero]
  · refine (((ha.thin p) z hz).hasSum.mul_left _).congr_fun fun m => ?_
    rw [Function.comp_apply,e,ite_eq_left (dvd_mul_right _ _),mul_comm]
    simp only [term,thin,Nat.cast_mul]
    have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    congr 3
    field_simp

end DM
end

-- Level
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {p n N k : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {F : ℂ → ℂ} {C : ℝ}

lemma Moderate.dilate (h : Moderate k C F) {r : ℝ} (hr : 0 < r) :
    Moderate k (C/r^((k:ℝ)/2)) (fun z => F (r*z)) := by
  have he (z : ℂ) : ((r:ℂ)*z).im = r*z.im := by simp
  refine ⟨div_pos h.pos (by positivity),fun z hz => ?_,fun z hz => ?_⟩
  · exact DifferentiableAt.comp (f := fun w : ℂ => (r:ℂ)*w) z
      (h.holo (r*z) (by rw [he]; exact mul_pos hr hz)) (by fun_prop)
  · have e := h.growth (r*z) (by rw [he]; exact mul_pos hr hz)
    rw [he,Real.mul_rpow hr.le hz.le,mul_comm (r^((k:ℝ)/2)),← mul_assoc] at e
    exact (le_div_iff₀ (by positivity)).mpr e

lemma upper_right (g : SL) (h : label n g = 1) : (n:ℤ) ∣ g 0 1 := by
  have he : reduce n g = 1 := congrArg Subtype.val h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← reduce_apply,he]
  simp

lemma level_info (g : SL) (h : label n g = 1) (d : p*N ∣ n) :
    (p:ℤ) ∣ g 0 1 ∧ (p:ℤ)*N ∣ g 1 0 ∧ (g 1 1:ZMod N) = 1 := by
  have hp : p ∣ n := dvd_trans (dvd_mul_right _ _) d
  have hN : N ∣ n := dvd_trans (dvd_mul_left _ _) d
  obtain ⟨hw,hd⟩ := lower_zero g h
  exact ⟨dvd_trans (by exact_mod_cast hp) (upper_right g h),
    dvd_trans (by exact_mod_cast d) hw,by simpa using weaken (v := 1) hN (by simpa using hd)⟩

variable [NeZero p]

lemma nice_lower (f : Form N k χ a) (d : p*N ∣ n) : Nice n k (lower p (series a)) := by
  obtain ⟨C,hC⟩ := form_bound f
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  refine ⟨?_,fun g hg z => ?_⟩
  · have h := hC.dilate (inv_pos.mpr hp)
    simp only [Complex.ofReal_inv,Complex.ofReal_natCast] at h
    unfold lower
    simp_rw [div_eq_mul_inv,mul_comm _ (p:ℂ)⁻¹]
    exact ⟨_,h⟩
  · obtain ⟨⟨b,hb⟩,hc,hd⟩ := level_info g hg d
    have he := g.property
    rw [Matrix.det_fin_two,hb] at he
    have hd' : g 0 0 * g 1 1 - b * ((p:ℤ)*g 1 0) = 1 := by
      linear_combination he
    have hdv : (N:ℤ) ∣ p*g 1 0 := dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left _ _) hc) _
    have h := f.modular _ _ _ _ hd' hdv _ (shr_pos p z.im_pos)
    rw [hd,map_one,one_mul,Int.cast_mul,Int.cast_natCast,
      mul_comm (p:ℂ) (g 1 0),mul_assoc _ (p:ℂ) _,mul_div_cancel₀ _ hp'] at h
    rw [lower,image_eq,top,ModularGroup.denom_apply,lower,← h,hb,Int.cast_mul,Int.cast_natCast]
    congr 1
    rw [div_right_comm]
    congr 1
    field_simp


lemma nice_raise (f : Form N k χ a) (d : p*N ∣ n) : Nice n k (raise p (series a)) := by
  obtain ⟨C,hC⟩ := form_bound f
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  refine ⟨?_,fun g hg z => ?_⟩
  · have h := hC.dilate hp
    simp only [Complex.ofReal_natCast] at h
    exact ⟨_,h⟩
  · obtain ⟨_,⟨c,hc⟩,hd⟩ := level_info g hg d
    have he := g.property
    rw [Matrix.det_fin_two,hc] at he
    have hd' : g 0 0 * g 1 1 - ((p:ℤ)*g 0 1) * ((N:ℤ)*c) = 1 := by
      linear_combination he
    have h := f.modular _ _ _ _ hd' (dvd_mul_right _ _) _ (dil_pos p z.im_pos)
    have hc' : (↑((N:ℤ)*c):ℂ) * (p*(z:ℂ)) = (g 1 0:ℂ)*z := by rw [hc]; push_cast; ring
    rw [hd,map_one,one_mul,hc'] at h
    rw [raise,image_eq,top,ModularGroup.denom_apply,raise,← h,Int.cast_mul,Int.cast_natCast]
    congr 1
    ring

end DM
end

-- Trace
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane

variable {n p k N : ℕ} {P : View} {C y : ℝ} {a b : ℕ → ℂ} {F : ℂ → ℂ}

lemma Frame.period_nat (h : Frame n C P) (z : ℍ) (i : ℕ) :
    sweep n P ((i:ℝ) +ᵥ z) = sweep n P z := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,add_comm,← vadd_vadd,h.period,ih]

variable [NeZero p]

lemma trace_view (k : ℕ) (ha : Fourier a) (b : ℕ → ℂ) (p : ℕ) [NeZero p] (z : ℍ) :
    ∑ j : ZMod p, dotView k (lower p (series a)) (series b) ((j.val:ℝ) +ᵥ z) 1 =
      p * dotView k (series (thin p a)) (series b) z 1 := by
  simp only [dot_def,vadd_im,coe_vadd,Complex.ofReal_natCast,series_nat,
    ← sum_mul,← mul_sum,trace_thin ha p z.im_pos]
  ring

lemma sweep_trace (ha : Fourier a) (hf : Nice n k (lower p (series a)))
    (hg : Nice n k (series b)) (z : ℍ) :
    sweep n (dotView k (lower p (series a)) (series b)) z =
    sweep n (dotView k (series (thin p a)) (series b)) z := by
  let P := dotView k (lower p (series a)) (series b)
  obtain ⟨C,_,h,_,_,_⟩ := common hf hg hf hg
  apply mul_left_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast NeZero.ne p)
  have he : ∑ j : ZMod p, sweep n P ((j.val:ℝ) +ᵥ z) = p * sweep n P z := by
    simp only [P,h.period_nat,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [← he]
  unfold sweep P
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← trace_view k ha b p]
  refine sum_congr rfl fun j _ => ?_
  rw [vadd_vadd,vadd_vadd,add_comm]

lemma lower_axis (ha : Fourier a) (hb : Fourier b) (hg : Moderate k C (series b))
    (hf : Nice n k (lower p (series a))) (hG : Nice n k (series b)) (hy : 0 < y) :
    axis n (dotView k (lower p (series a)) (series b)) y =
    n * heat0 k (thin p a) b y := by
  have he := axis_heat n (ha.thin p) hb hg hy (v := 0) (by simp)
  rw [height,sub_zero,div_one] at he
  rw [heat0,← he,axis,axis]
  exact intervalIntegral.integral_congr fun _ _ => sweep_trace ha hf hG _

lemma raise_axis (ha : Fourier a) (hb : Fourier b) (hg : Moderate k C (series b))
    (n : ℕ) (p : ℕ) [NeZero p] (hy : 0 < y) :
    axis n (dotView k (raise p (series a)) (series b)) y =
    n * heat0 k (stretch p a) b y := by
  have he := axis_heat n (ha.stretch p) hb hg hy (v := 0) (by simp)
  rw [height,sub_zero,div_one] at he
  rw [heat0,← he,axis,axis]
  apply intervalIntegral.integral_congr
  intro x _
  unfold sweep
  refine sum_congr rfl fun i _ => ?_
  dsimp only [energy]
  change dotView _ _ _ _ _ = dotView _ _ _ _ _
  rw [dot_def,dot_def,show ∀ z : ℍ, series (stretch p a) z = raise p (series a) z from
    fun z => (stretch_sum ha p z.im_pos).tsum_eq]

end DM
end
