import Conjectures.CenterManuscripts.PlaneMazurBound.Base
import Conjectures.CenterManuscripts.PlaneMazurBound.Disk23
import Conjectures.CenterManuscripts.FieldMordellWeil.MathlibBasic

noncomputable section
namespace Level23
open Polynomial

def N (f g : ℚ[X]) : ℚ := resultant f g / f.leadingCoeff ^ g.natDegree

variable {f g j u s l w : ℚ[X]} {m n : ℕ}

theorem mul_pad (f g j : ℚ[X]) (m n k : ℕ) (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ n) (hj : j.natDegree ≤ k) :
    resultant f (g*j) m (n+k) = resultant f g m n * resultant f j m k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_add_add_comm, resultant_add_right_deg _ _ _ _ _ natDegree_mul_le,
    resultant_mul_right _ _ _ _ hf, resultant_add_right_deg f g _ _ a le_rfl,
    resultant_add_right_deg f j _ _ b le_rfl,pow_add]
  ring

theorem n_pad (hf : f ≠ 0) (hg : g.natDegree ≤ n) :
    resultant f g f.natDegree n = f.leadingCoeff ^ n * N f g := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, N, pow_add, ← leadingCoeff]
  have hl := leadingCoeff_ne_zero.mpr hf
  field_simp

theorem n_eq (hf : f ≠ 0) (hd : f ∣ g - j) : N f g = N f j := by
  obtain ⟨p,hp⟩ := hd
  let k := g.natDegree + j.natDegree + p.natDegree + f.natDegree
  have eq : resultant f g f.natDegree k = resultant f j f.natDegree k := by
    have hh : g = j + f*p := by linear_combination hp
    rw [hh,resultant_add_mul_right _ _ _ _ _ (by unfold k; omega) le_rfl]
  rw [n_pad hf (by unfold k; omega),n_pad hf (by unfold k; omega)] at eq
  exact mul_left_cancel₀ (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf)) eq

theorem n_mul (hf : f ≠ 0) (g j : ℚ[X]) : N f (g*j) = N f g * N f j := by
  have e := mul_pad f g j _ _ _ le_rfl le_rfl le_rfl
  rw [n_pad hf natDegree_mul_le,n_pad hf le_rfl,n_pad hf le_rfl,pow_add,
      mul_mul_mul_comm (f.leadingCoeff ^ g.natDegree) (N f g)] at e
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf))
    (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf))) e

theorem n_square (hf : f ≠ 0) (g : ℚ[X]) : N f (g^2) = (N f g)^2 := by
  rw [sq,n_mul hf,sq]

theorem n_const (t : ℚ) : N f (C t) = t ^ f.natDegree := by
  rw [N,natDegree_C,resultant_C_zero_right,pow_zero,div_one]

theorem n_product (hf : f ≠ 0) (hg : g ≠ 0) (j : ℚ[X]) :
    N (f*g) j = N f j * N g j := by
  unfold N
  rw [natDegree_mul hf hg, resultant_mul_left _ _ _ _ le_rfl,leadingCoeff_mul,mul_pow]
  exact (div_mul_div_comm _ _ _ _).symm

end Level23
end

noncomputable section
namespace Level23
open Polynomial
variable {f u s l w : ℚ[X]} {d : ℚ}

theorem nonvanishing (hu : u.natDegree = 2) (hsq : Squarefree u)
    (hl : l.natDegree ≤ 3) (hw : w ≠ 0) (hd : d ≠ 0) :
    l^2 - C d*u*w^2 ≠ 0 := by
  intro hz
  have he := sub_eq_zero.mp hz
  have un : u ≠ 0 := fun e => by simp [e] at hu
  have cn : C d ≠ 0 := C_ne_zero.mpr hd
  have ul : u ∣ l := (hsq.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have uw : u ∣ w := by
    have e := pow_dvd_pow_of_dvd ul 2
    rw [he,sq u,mul_comm (C d),mul_assoc,mul_dvd_mul_iff_left un] at e
    exact (hsq.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
      (((isUnit_iff_ne_zero.mpr hd).map C).dvd_mul_left.mp e)
  obtain ⟨t,ht⟩ := ul
  obtain ⟨v,hv⟩ := uw
  have h : t^2 = C d*u*v^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 un)
    rw [ht,hv] at he
    linear_combination he
  have ut : u ∣ t := (hsq.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (by rw [h]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have tn : t ≠ 0 := by
    intro e
    have nd := mul_ne_zero (mul_ne_zero cn un) (pow_ne_zero 2 hw)
    exact nd (by rw [←he,ht,e,mul_zero,zero_pow (by decide)])
  rw [ht,natDegree_mul un tn] at hl
  have := natDegree_le_of_dvd ut tn
  omega

theorem identity (hf : f.natDegree = 6) (hu : u.natDegree = 2) (hsq : Squarefree u)
    (hd : d ≠ 0) (hl : l.natDegree ≤ 3) (hw : w.natDegree ≤ 2) (hn : w ≠ 0)
    (hsl : f ∣ l-s*w) (hs : f ∣ s^2-C d*u) :
    ∃ c : ℚ, c ≠ 0 ∧ l^2 - C d*u*w^2 = C c*f := by
  have h : f ∣ l^2-C d*u*w^2 := by
    rw [show l^2-C d*u*w^2 = (l-s*w)*(l+s*w)+(s^2-C d*u)*w^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left hsl _) (dvd_mul_of_dvd_left hs _)
  obtain ⟨q,hq⟩ := h
  have nd := nonvanishing hu hsq hl hn hd
  have fn : f ≠ 0 := fun e => by simp [e] at hf
  have qn : q ≠ 0 := fun e => nd (by rw [hq,e,mul_zero])
  have hl' : (l^2).natDegree ≤ 6 := by rw [natDegree_pow]; omega
  have hw' : (C d*u*w^2).natDegree ≤ 6 := by
    apply natDegree_mul_le.trans
    rw [natDegree_pow]
    have := natDegree_C_mul_le d u
    omega
  have hdg := (natDegree_sub_le _ _).trans (max_le hl' hw')
  rw [hq,natDegree_mul fn qn] at hdg
  have he := eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)
  exact ⟨q.coeff 0,fun h => qn (he.trans (by rw [h,map_zero])),by rw [hq,← he,mul_comm]⟩
end Level23
end

noncomputable section
namespace Level23
open Polynomial Module
variable {f u s l w : ℚ[X]} {d : ℚ}

theorem interpolation (hf : f.natDegree = 6) (s : ℚ[X]) :
    ∃ l w : ℚ[X], l.natDegree ≤ 3 ∧ w.natDegree ≤ 2 ∧ w ≠ 0 ∧ f ∣ l-s*w := by
  have fn : f ≠ 0 := fun e => by simp [e] at hf
  let : Module.Finite ℚ (AdjoinRoot f) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux fn)
  let (n : ℕ) : Module.Finite ℚ (degreeLT ℚ n) :=
    Module.Finite.equiv (degreeLTEquiv ℚ n).symm
  let j : (degreeLT ℚ 4 × degreeLT ℚ 3) →ₗ[ℚ] AdjoinRoot f :=
    { toFun := fun p => AdjoinRoot.mk f (p.1.val - s*p.2.val)
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, ← map_add]
        apply congrArg (AdjoinRoot.mk f)
        ring
      map_smul' := by
        intro c p
        change AdjoinRoot.mk f (c • p.1.val - s*(c • p.2.val)) =
          c • AdjoinRoot.mk f (p.1.val - s*p.2.val)
        rw [mul_smul_comm, ← smul_sub, smul_eq_C_mul, map_mul]
        rw [Algebra.smul_def]
        rfl }
  have hn : LinearMap.ker j ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [(AdjoinRoot.powerBasis fn).finrank, AdjoinRoot.powerBasis_dim, hf, finrank_prod,
        (degreeLTEquiv ℚ 4).finrank_eq, (degreeLTEquiv ℚ 3).finrank_eq]
    simp
  obtain ⟨⟨l,w⟩,hj,hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hs : f ∣ l.val - s*w.val := AdjoinRoot.mk_eq_zero.mp (LinearMap.mem_ker.mp hj)
  have lt (n : ℕ) (p : degreeLT ℚ (n+1)) : p.val.natDegree ≤ n := by
    by_cases h : p.val = 0
    · simp [h]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp p.property))
  refine ⟨l.val,w.val,lt 3 l,lt 2 w,?_,hs⟩
  intro h
  rw [h,mul_zero,sub_zero] at hs
  have e : l.val = 0 := by
    by_contra ne
    have := natDegree_le_of_dvd hs ne
    have := lt 3 l
    omega
  exact hnz (Prod.ext (Subtype.ext e) (Subtype.ext h))
end Level23
end

noncomputable section
namespace Level23
open Polynomial
variable {f g u s l w : ℚ[X]} {m n : ℕ} {d c : ℚ}

theorem sep_coprime (hf : Squarefree f) (hc : c ≠ 0)
    (he : l^2 - C d * u * w^2 = C c * f) : IsCoprime f w := by
  apply isRelPrime_iff_isCoprime.mp
  intro p hpf hpw
  have hpl : p ∣ l^2 := by
    rw [show l^2 = C c * f + C d * u * w^2 by linear_combination he]
    exact dvd_add (dvd_mul_of_dvd_right hpf _)
      (dvd_mul_of_dvd_right (dvd_trans hpw (dvd_pow_self _ (by decide))) _)
  have rel : IsCoprime l w := by
    apply isRelPrime_iff_isCoprime.mp
    intro a hl hw
    have ha : a^2 ∣ C c * f := by
      rw [← he]
      exact dvd_sub (pow_dvd_pow_of_dvd hl 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hw 2) _)
    have hc' := (isUnit_iff_ne_zero.mpr hc).map (C : ℚ →+* ℚ[X])
    exact hf a (sq a ▸ (hc'.dvd_mul_left.mp ha))
  have hcp := (show IsCoprime (l^2) w from rel.pow_left).of_isCoprime_of_dvd_left hpl
  exact (isCoprime_self.mp (hcp.of_isCoprime_of_dvd_right hpw))

theorem res_l (hl : l.natDegree ≤ 3) (hu : u.natDegree ≤ 2) (hw : w.natDegree ≤ 2)
    (he : l^2 - C d * u * w^2 = C c * f) :
    c^3 * resultant f l 6 3 = (-d)^3 * resultant u l 2 3 * resultant l w 3 2 ^ 2 := by
  have eq : C c * f = C (-d)*(u*(w*w)) + l*l := by
    rw [map_neg]
    linear_combination -he
  have hh := resultant_add_mul_right l (C (-d)*(u*(w*w))) l 3 6 (by omega) hl
  rw [← eq,resultant_C_mul_right,resultant_C_mul_right] at hh
  have hww : (w*w).natDegree ≤ 4 := natDegree_mul_le.trans (by omega)
  rw [mul_pad l u (w*w) 3 2 4 hl hu hww,mul_pad l w w 3 2 2 hl hw hw,
    resultant_comm l f,resultant_comm l u] at hh
  norm_num at hh
  linear_combination hh

theorem res_w (hl : l.natDegree ≤ 3) (hw : w.natDegree ≤ 2)
    (hu : u.natDegree ≤ 2) (he : l^2 - C d * u * w^2 = C c * f) :
    c^2 * resultant f w 6 2 = resultant l w 3 2 ^ 2 := by
  have eq : C c * f = l*l + w*(-(C d * u * w)) := by linear_combination -he
  have hdeg : (C d * u).natDegree ≤ 2 := natDegree_C_mul_le _ _ |>.trans hu
  have hh := resultant_add_mul_right w (l*l) (-(C d*u*w)) 2 6 (by
    rw [natDegree_neg]
    have h := natDegree_mul_le (p := C d*u) (q := w)
    omega) hw
  rw [← eq,resultant_C_mul_right,mul_pad w l l 2 3 3 hw hl hl,resultant_comm w f,
      resultant_comm w l] at hh
  norm_num at hh
  linear_combination hh

theorem matching (hdeg : f.natDegree = 6) (hf : Squarefree f)
    (hu : u.natDegree = 2) (hmon : u.Monic)
    (hl : l.natDegree ≤ 3) (hw : w.natDegree ≤ 2) (hd : d ≠ 0) (hc : c ≠ 0)
    (he : l^2 - C d * u * w^2 = C c * f)
    (hsl : f ∣ l-s*w) (hs : f.leadingCoeff * N f s = -d^3 * N u g) :
    N u l = c * N u g := by
  have fn : f ≠ 0 := fun e => by simp [e] at hdeg
  have fl := leadingCoeff_ne_zero.mpr fn
  have hfw := sep_coprime hf hc he
  have nw : N f w ≠ 0 :=
    div_ne_zero (resultant_ne_zero _ _ hfw) (pow_ne_zero _ fl)
  have hn : resultant f w 6 2 ≠ 0 := by
    rw [←hdeg, n_pad fn hw]
    exact mul_ne_zero (pow_ne_zero _ fl) nw
  have hfl : resultant f l 6 3 = (f.leadingCoeff * N f s) * resultant f w 6 2 := by
    rw [← hdeg,n_pad fn hl,n_pad fn hw,n_eq fn hsl,n_mul fn]
    ring
  have hul : resultant u l 2 3 = N u l := by
    rw [←hu,n_pad hmon.ne_zero hl,hmon.leadingCoeff,one_pow,one_mul]
  have h := res_l hl hu.le hw he
  rw [hfl,hs,hul,← res_w hl hw hu.le he] at h
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hd)
    (pow_ne_zero 2 hc)) hn)
  linear_combination h

end Level23
end

noncomputable section
namespace Level23
open Polynomial
variable {f u a b s g : ℚ[X]} {d : ℚ}

theorem signed_norm (hdeg : f.natDegree = 6) (hu : u.natDegree = 2) (hm : u.Monic)
    (hs : f ∣ s^2-C d*u) (hg : u ∣ g^2-f) :
    (f.leadingCoeff * N f s)^2 = (d^3 * N u g)^2 := by
  have fn : f ≠ 0 := fun e => by simp [e] at hdeg
  have h := resultant_comm f u 6 2
  norm_num at h
  have e : f.leadingCoeff ^ 2 * N f u = N u f := by
    have eq := n_pad (f := f) (g := u) fn hu.le
    rw [hdeg] at eq
    have eq' := n_pad (f := u) (g := f) hm.ne_zero hdeg.le
    rw [hu,hm.leadingCoeff,one_pow,one_mul] at eq'
    exact eq.symm.trans (h.trans eq')
  rw [mul_pow,mul_pow,← n_square fn,← n_square hm.ne_zero,n_eq fn hs,
    n_eq hm.ne_zero hg,n_mul fn,n_const,hdeg,← e]
  ring

theorem flip (ha : a.natDegree = 3) (hb : b.natDegree = 3) (hc : IsCoprime a b)
    (hs : a*b ∣ s^2-C d*u) :
    ∃ t : ℚ[X], a*b ∣ t^2-C d*u ∧ N (a*b) t = - N (a*b) s := by
  have an : a ≠ 0 := fun e => by simp [e] at ha
  have bn : b ≠ 0 := fun e => by simp [e] at hb
  obtain ⟨v,w,hvw⟩ := hc
  let t := (v*a-w*b)*s
  have h1 : a ∣ t - (-s) := by
    refine ⟨2*v*s,?_⟩
    unfold t
    linear_combination -s * hvw
  have h2 : b ∣ t - s := by
    refine ⟨-2*w*s,?_⟩
    unfold t
    linear_combination s * hvw
  refine ⟨t,?_,?_⟩
  · have h : a*b ∣ t^2-s^2 := by
      rw [sq_sub_sq]
      rw [sub_neg_eq_add] at h1
      exact mul_dvd_mul h1 h2
    have hsum := dvd_add h hs
    rw [sub_add_sub_cancel] at hsum
    exact hsum
  · rw [n_product an bn,n_product an bn,n_eq an h1,n_eq bn h2,
      show -s = C (-1:ℚ) * s by simp,n_mul an,n_const,ha]
    ring

theorem choose_square_root (ha : a.natDegree = 3) (hb : b.natDegree = 3)
    (hc : IsCoprime a b) (hu : u.natDegree = 2) (hm : u.Monic)
    (hs : a*b ∣ s^2-C d*u) (hg : u ∣ g^2-a*b) :
    ∃ t : ℚ[X], a*b ∣ t^2-C d*u ∧ (a*b).leadingCoeff * N (a*b) t = -d^3 * N u g := by
  have an : a ≠ 0 := fun e => by simp [e] at ha
  have bn : b ≠ 0 := fun e => by simp [e] at hb
  have hdeg : (a*b).natDegree = 6 := by rw [natDegree_mul an bn,ha,hb]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (signed_norm hdeg hu hm hs hg) with h|h
  · obtain ⟨t,ht,hn⟩ := flip ha hb hc hs
    exact ⟨t,ht,by rw [hn,mul_neg,h,neg_mul]⟩
  · exact ⟨s,hs,by rw [h,neg_mul]⟩

end Level23
end

noncomputable section
namespace Level23
open Polynomial
variable {f g u s l w z : ℚ[X]} {d c : ℚ}

theorem scalar (hu : u.natDegree = 2) (hm : u.Monic) (hz : z.natDegree ≤ 1)
    (hd : u ∣ z^2-C c) (hn : N u z = c) (hc : c ≠ 0) :
    ∃ t : ℚ, z = C t ∧ c = t^2 := by
  obtain ⟨a,b,he⟩ := exists_eq_X_add_C_of_natDegree_le_one hz
  by_cases ha : a = 0
  · have hb : z = C b := by rw [he,ha,map_zero,zero_mul,zero_add]
    rw [hb,n_const,hu] at hn
    exact ⟨b,hb,hn.symm⟩
  let r := -b/a
  have hzr : z = C a * (X-C r) := by
    rw [he,mul_sub,←map_mul,show a*r = -b by unfold r; field_simp,map_neg,sub_neg_eq_add]
  have nd : z.natDegree = 1 := by
    rw [hzr,natDegree_C_mul ha,natDegree_X_sub_C]
  have lc : (z^2-C c).leadingCoeff = a^2 := by
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree
      (by rw [natDegree_C,natDegree_pow,nd]; decide)),leadingCoeff_pow,hzr,
      (monic_X_sub_C r).leadingCoeff_C_mul]
  have heq := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hm hd
    (by rw [natDegree_sub_C,natDegree_pow,nd,hu])
  rw [lc] at heq
  have ev := congrArg (eval r) heq
  rw [hzr] at ev
  simp only [eval_sub,eval_pow,eval_mul,eval_C,eval_X,sub_self,mul_zero,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_sub] at ev
  have nr : N u (X-C r) = eval r u := by
    have h := resultant_X_sub_C_pow_right u r 2 1 hu.le
    rw [pow_one] at h
    have h1 := n_pad (g := X-C r) hm.ne_zero (natDegree_X_sub_C r).le
    rw [hu, hm.leadingCoeff,one_pow,one_mul] at h1
    rw [←h1,h]
    ring
  rw [hzr,n_mul hm.ne_zero,n_const,hu,nr,←ev] at hn
  exact False.elim (hc (neg_eq_self.mp hn))


theorem ratio (hu : u.natDegree = 2) (hm : u.Monic) (hg : IsCoprime u g)
    (hd : u ∣ l^2-C c*g^2) (hn : N u l = c * N u g) (hc : c ≠ 0) :
    ∃ t : ℚ, u ∣ l-C t*g ∧ c = t^2 := by
  have hng : N u g ≠ 0 := div_ne_zero (resultant_ne_zero _ _ hg)
    (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hm.ne_zero))
  obtain ⟨v,w,hvw⟩ := hg
  let z := (w*l) % u
  have hz : z.natDegree ≤ 1 := by
    have h := natDegree_mod_lt (w*l) (show u.natDegree ≠ 0 by omega)
    change z.natDegree < _ at h
    omega
  have he : u ∣ l-z*g := by
    refine ⟨v*l+(w*l / u)*g,?_⟩
    unfold z
    linear_combination -l*hvw - g*(EuclideanDomain.mod_add_div (w*l) u)
  have h' : u ∣ z^2-C c := by
    apply (show IsCoprime u (g^2) from (show IsCoprime u g from ⟨v,w,hvw⟩).pow_right).dvd_of_dvd_mul_right
    rw [show (z^2-C c)*g^2 = l^2-C c*g^2 - (l-z*g)*(l+z*g) by ring]
    exact dvd_sub hd (dvd_mul_of_dvd_left he _)
  have hn' : N u z = c := by
    rw [n_eq hm.ne_zero he,n_mul hm.ne_zero] at hn
    exact mul_right_cancel₀ hng hn
  obtain ⟨t,ht,ht'⟩ := scalar hu hm hz h' hn' hc
  rw [ht] at he
  exact ⟨t,he,ht'⟩
end Level23
end

noncomputable section
namespace Level23
open Polynomial
variable {a b u g s : ℚ[X]} {d : ℚ}

theorem halving (ha : a.natDegree = 3) (hb : b.natDegree = 3)
    (hc : IsCoprime a b) (hf : Squarefree (a*b))
    (hu : u.natDegree = 2) (hm : u.Monic) (hsq : Squarefree u) (hcg : IsCoprime u g)
    (hd : d ≠ 0) (hs : a*b ∣ s^2-C d*u) (hg : u ∣ g^2-a*b) :
    ∃ (l w : ℚ[X]) (t : ℚ), l.natDegree ≤ 3 ∧ w.natDegree ≤ 2 ∧ Prim w ∧
      t ≠ 0 ∧ l^2-C d*u*w^2 = C (t^2)*(a*b) ∧ u ∣ l-C t*g := by
  have an : a ≠ 0 := fun e => by simp [e] at ha
  have bn : b ≠ 0 := fun e => by simp [e] at hb
  have hdeg : (a*b).natDegree = 6 := by rw [natDegree_mul an bn,ha,hb]
  obtain ⟨r,hr,hn⟩ := choose_square_root ha hb hc hu hm hs hg
  obtain ⟨p,q,hp,hq,hq0,he⟩ := interpolation hdeg r
  obtain ⟨k,hk,hkw⟩ := prim_scale hq hq0
  let l := C k*p
  let w := C k*q
  have hl : l.natDegree ≤ 3 := (natDegree_C_mul_le k p).trans hp
  have hw : w.natDegree ≤ 2 := (natDegree_C_mul_le k q).trans hq
  have hw0 : w ≠ 0 := mul_ne_zero (C_ne_zero.mpr hk) hq0
  have hsl : a*b ∣ l-r*w := by
    rw [show l-r*w = C k*(p-r*q) by unfold l w; ring]
    exact dvd_mul_of_dvd_right he _
  obtain ⟨c,hc0,hc1⟩ := identity hdeg hu hsq hd hl hw hw0 hsl hr
  have nm := matching hdeg hf hu hm hl hw hd hc0 hc1 hsl hn
  have hv : u ∣ l^2-C c*g^2 := by
    rw [show l^2-C c*g^2 = u*(C d*w^2) - C c*(g^2-a*b) by linear_combination hc1]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hg _)
  obtain ⟨t,ht,ct⟩ := ratio hu hm hcg hv nm hc0
  exact ⟨l,w,t,hl,hw,hkw,fun h => hc0 (by rw [ct,h]; norm_num),ct ▸ hc1,ht⟩
end Level23
end

noncomputable section
namespace Level23
open Polynomial
variable {a b p q f W s : ℚ[X]} {d : ℚ}

theorem join_roots (hc : IsCoprime a b) (ha : a ∣ p^2-C d*W) (hb : b ∣ q^2-C d*W) :
    ∃ s : ℚ[X], a*b ∣ s^2-C d*W := by
  have hh := hc
  obtain ⟨v,w,hvw⟩ := hc
  let s := v*a*q+w*b*p
  have h1 : a ∣ s-p := ⟨v*(q-p),by unfold s; linear_combination p*hvw⟩
  have h2 : b ∣ s-q := ⟨w*(p-q),by unfold s; linear_combination q*hvw⟩
  refine ⟨s,hh.mul_dvd ?_ ?_⟩
  · rw [show s^2-C d*W=(s-p)*(s+p)+(p^2-C d*W) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) ha
  · rw [show s^2-C d*W=(s-q)*(s+q)+(q^2-C d*W) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h2 _) hb

theorem change_d (hd : d ≠ 0) (hs : f ∣ s^2-C d*W) :
    ∃ (d : ℚ) (s : ℚ[X]), (E d 0 ∨ E d 1) ∧ f ∣ s^2-C d*W := by
  let n := -(padicValRat 2 d / 2)
  let u := (2:ℚ)^n
  have hu : u ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hn : u^2 * d ≠ 0 := mul_ne_zero (pow_ne_zero _ hu) hd
  refine ⟨u^2*d,C u*s,?_,?_⟩
  · have hv : padicValRat 2 u = n := by
      unfold u
      rw [padicValRat.zpow,e2.eq,mul_one]
    have he := padicValRat.mul (p := 2) (pow_ne_zero 2 hu) hd
    rw [padicValRat.pow,hv] at he
    unfold n at he
    rcases (show padicValRat 2 (u^2*d) = 0 ∨ padicValRat 2 (u^2*d) = 1 by omega) with h|h
    · exact .inl ⟨hn,h⟩
    · exact .inr ⟨hn,h⟩
  · rw [map_mul,map_pow,mul_pow,mul_assoc,←mul_sub]
    exact dvd_mul_of_dvd_right hs _
end Level23
end

/- The construction of the integral generator and the unit index argument adapt
MazurThirteenRationalLocus.Root and UnitIndex. The integral matrix argument adapts
MazurThirteenRationalLocus.Disc and Vasily Ilin's XOneEighteenTwoDivisionMinkowski,
Vilin97/MazurTheorem at 9327963d4ec14fba49c7b14b004fd00707ffc2e9, Apache 2.0. -/

noncomputable section

namespace X23
open Polynomial NumberField Module NumberField.InfinitePlace

def F : ℚ[X] := X^3-X+1
private def FZ : ℤ[X] := X^3-X+1

theorem monic_F : F.Monic := by unfold F; monicity!
theorem deg_F : F.natDegree = 3 := by unfold F; compute_degree!
private theorem monic_FZ : FZ.Monic := by unfold FZ; monicity!
private theorem cast_FZ : FZ.map (Int.castRingHom ℚ) = F := by simp [FZ,F]

theorem irred_F : Irreducible F := by
  rw [← cast_FZ]
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic_FZ.isPrimitive).mp
  have h : FZ.natDegree = 3 := by unfold FZ; compute_degree!
  rw [monic_FZ.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot monic_FZ.ne_zero]
  intro x hx
  simp [FZ, IsRoot] at hx
  have hu : IsUnit x := isUnit_iff_exists_inv.mpr ⟨1-x^2, by linear_combination -hx⟩
  rcases Int.isUnit_iff.mp hu with rfl|rfl <;> norm_num at hx

instance : Fact (Irreducible F) := ⟨irred_F⟩
abbrev K := AdjoinRoot F

def z : K := AdjoinRoot.root F

theorem eval_mk (p : ℚ[X]) : aeval z p = AdjoinRoot.mk F p := by
  have h : (aeval z : ℚ[X] →ₐ[ℚ] K).toRingHom = AdjoinRoot.mk F := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    exact aeval_X z
  exact DFunLike.congr_fun h p

theorem degree : finrank ℚ K = 3 := by
  rw [(AdjoinRoot.powerBasis monic_F.ne_zero).finrank, AdjoinRoot.powerBasis_dim, deg_F]

theorem root_F : aeval z F = 0 := by rw [eval_mk, AdjoinRoot.mk_eq_zero]

def α : 𝓞 K := by
  refine ⟨z,FZ,monic_FZ,?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap ℚ]
  change aeval z (FZ.map (Int.castRingHom ℚ)) = 0
  rw [cast_FZ,root_F]

theorem z_cubic : z^3-z+1 = 0 := by simpa [F] using root_F

theorem cubic : α^3-α+1 = 0 := by
  apply Subtype.ext
  exact z_cubic

def β : 𝓞 K := α^2 - 3*α + 2

theorem beta_cubic : β^3-8*β^2+3*β-7 = 0 := by
  unfold β
  linear_combination (α^3 - 9*α^2 + 26*α - 25) * cubic

theorem basis_discr :
    Algebra.discr ℚ (AdjoinRoot.powerBasis monic_F.ne_zero).basis = -23 := by
  have hd : F.derivative.natDegree = F.natDegree - 1 := by
    rw [deg_F]
    simp only [F, derivative_add, derivative_sub, derivative_pow, derivative_X,
      derivative_one, Nat.cast_ofNat, Nat.reduceSub]
    compute_degree!
  refine (AdjoinRoot.discr_powerBasis_eq_discr monic_F hd).trans ?_
  rw [Polynomial.discr_of_degree_eq_three (f:=F) (by unfold F; compute_degree!)]
  norm_num [F, coeff_X, coeff_X_pow, coeff_one]

private theorem discr_factor {L : Type*} [Field L] [NumberField L] {n : ℕ}
    (b : Basis (Fin n) ℚ L) (h : ∀ j, IsIntegral ℤ (b j))
    {d : ℤ} (he : Algebra.discr ℚ b = (d : ℚ)) :
    ∃ t : ℤ, d = t^2 * NumberField.discr L := by
  let e := (integralBasis L).indexEquiv b
  let b' := (integralBasis L).reindex e
  have hdisc : Algebra.discr ℚ b' = (NumberField.discr L : ℚ) := by
    simp only [b', Basis.coe_reindex, Algebra.discr_reindex, NumberField.coe_discr]
  have hentry : ∀ i j, IsIntegral ℤ (b'.toMatrix b i j) := by
    intro i j
    let x : 𝓞 L := ⟨b j, h j⟩
    have hx := NumberField.integralBasis_repr_apply (K := L) x (e.symm i)
    rw [Basis.toMatrix_apply]
    change IsIntegral ℤ (b'.repr (x : L) i)
    rw [show b'.repr (x : L) i = (integralBasis L).repr (x : L) (e.symm i) by
      simp only [b', Basis.repr_reindex_apply], hx]
    exact isIntegral_algebraMap
  have heq : Algebra.discr ℚ b = (b'.toMatrix b).det ^ 2 * Algebra.discr ℚ b' := by
    nth_rw 1 [← b'.toMatrix_map_vecMul b]
    rw [Algebra.discr_of_matrix_vecMul]
  obtain ⟨t,ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hentry)
  rw [he, hdisc, ← ht] at heq
  refine ⟨t, Rat.intCast_inj.mp ?_⟩
  rw [Int.cast_mul, Int.cast_pow]
  simpa only [algebraMap.coe_inj, eq_intCast] using heq

theorem field_discr : NumberField.discr K = -23 := by
  let b := AdjoinRoot.powerBasis monic_F.ne_zero
  have hi : ∀ j, IsIntegral ℤ (b.basis j) := by
    intro j
    rw [b.basis_eq_pow]
    exact α.property.pow _
  obtain ⟨t,ht⟩ := discr_factor b.basis hi (d := -23) (by simpa [b] using basis_discr)
  have hp : Prime (-23 : ℤ) := by
    exact Prime.neg (Nat.prime_iff_prime_int.mp (show Nat.Prime 23 by decide))
  have hu : IsUnit t := hp.squarefree t ⟨NumberField.discr K, by rw [← sq]; exact ht⟩
  rcases Int.isUnit_iff.mp hu with rfl|rfl <;> norm_num at ht <;> exact ht.symm

theorem complex_places : nrComplexPlaces K = 1 := by
  have h := card_add_two_mul_card_eq_rank K
  rw [degree] at h
  by_contra he
  have h0 : nrComplexPlaces K = 0 := by omega
  have hh := NumberField.sign_discr K
  rw [field_discr, h0, pow_zero] at hh
  exact (by decide : (-23 : ℤ).sign ≠ 1) hh

theorem principal : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  rw [field_discr,complex_places,degree]
  calc
    _ < (2 * ((3.14 : ℝ) / 4) ^ 1 * ((3:ℝ)^3 / (Nat.factorial 3))) ^ 2 := by
      norm_num [Nat.factorial]
    _ ≤ _ := by
      simp only [Nat.cast_ofNat]
      gcongr
      exact Real.pi_gt_d2.le

private theorem sqker (L : Type*) [Field L] [NumberField L] :
    Nat.card (nsmulAddMonoidHom (α := Additive (𝓞 L)ˣ) 2).ker = 2 := by
  classical
  let D := (nsmulAddMonoidHom (α := Additive (𝓞 L)ˣ) 2).ker
  let f : Bool → D := fun b =>
    if b then ⟨Additive.ofMul (-1 : (𝓞 L)ˣ), show ((-1 : (𝓞 L)ˣ)^2) = 1 by simp⟩
    else ⟨0, by simp⟩
  have hf : Function.Bijective f := by
    constructor
    · intro b c h
      have h' := congrArg (fun z : D => (z.1.toMul : 𝓞 L)) h
      cases b <;> cases c <;> norm_num [f] at *
    · intro z
      have hz : z.1.toMul ^ 2 = 1 := z.property
      have hsq : (z.1.toMul : 𝓞 L)^2 = 1 := by
        simpa using congrArg (fun x : (𝓞 L)ˣ => (x : 𝓞 L)) hz
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact ⟨false, Subtype.ext (Additive.toMul.injective (Units.ext h.symm))⟩
      · exact ⟨true, Subtype.ext (Additive.toMul.injective (Units.ext h.symm))⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (by simp)

theorem sqIndex : Nat.card (Units.modPow (𝓞 K) 2) = 4 := by
  have h := card_add_two_mul_card_eq_rank K
  rw [complex_places, degree] at h
  have hr : NumberField.Units.rank K = 1 := by
    rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces, complex_places]
    omega
  let : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.mpr inferInstance
  have hi := AddSubgroup.index_range_nsmul_of_fg
    (Additive (𝓞 K)ˣ) (by decide : (2:ℕ) ≠ 0)
  rw [NumberField.Units.finrank_eq, hr, sqker K] at hi
  change (nsmulAddMonoidHom (α := Additive (𝓞 K)ˣ) 2).range.index = 4
  norm_num at hi ⊢
  exact hi

end X23
end

noncomputable section

namespace X23

open NumberField Polynomial

abbrev Triple (A : Type) := A × A × A

def poly (x : Triple ℤ) : 𝓞 K :=
  x.1 + x.2.1 * α + x.2.2 * α^2

def prod {A : Type} [CommRing A] (x y : Triple A) : Triple A :=
  (x.1*y.1 - x.2.1*y.2.2 - x.2.2*y.2.1,
   x.1*y.2.1 + x.2.1*y.1 + x.2.1*y.2.2 + x.2.2*y.2.1 - x.2.2*y.2.2,
   x.1*y.2.2 + x.2.1*y.2.1 + x.2.2*y.1 + x.2.2*y.2.2)

theorem poly_prod (x y : Triple ℤ) : poly x * poly y = poly (prod x y) := by
  unfold poly prod
  push_cast
  linear_combination ((x.2.2:𝓞 K) * y.2.2 * α + x.2.1 * (y.2.2:𝓞 K) +
    x.2.2 * (y.2.1:𝓞 K)) * cubic

private theorem adjoin_repr (v : K) (hv : v ∈ Algebra.adjoin ℤ {z}) :
    ∃ x : Triple ℤ, v = (poly x : K) := by
  induction hv using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨(0,1,0), by simp [poly, show (α:K) = z from rfl]⟩
  | algebraMap r =>
    exact ⟨(r,0,0), by simp [poly]⟩
  | add v w _ _ hv hw =>
    obtain ⟨x,rfl⟩ := hv
    obtain ⟨y,rfl⟩ := hw
    exact ⟨(x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2),by simp [poly]; ring⟩
  | mul v w _ _ hv hw =>
    obtain ⟨x,rfl⟩ := hv
    obtain ⟨y,rfl⟩ := hw
    exact ⟨prod x y,by rw [← poly_prod]; simp⟩

theorem repr23 (u : 𝓞 K) : ∃ x : Triple ℤ, (-23:𝓞 K) * u = poly x := by
  have hu := Algebra.discr_mul_isIntegral_mem_adjoin ℚ
    (B := AdjoinRoot.powerBasis monic_F.ne_zero)
    (show IsIntegral ℤ (AdjoinRoot.powerBasis monic_F.ne_zero).gen from α.property) u.property
  have hu0 : (-23:ℚ) • (u:K) ∈ Algebra.adjoin ℤ {z} :=
    Eq.mp (congrArg (fun t : ℚ => t • (u:K) ∈ Algebra.adjoin ℤ {z}) basis_discr) hu
  rw [Algebra.smul_def] at hu0
  have hu' : (-23:K) * (u:K) ∈ Algebra.adjoin ℤ {z} := by
    simpa using hu0
  obtain ⟨x,hx⟩ := adjoin_repr _ hu'
  refine ⟨x,?_⟩
  apply IsFractionRing.injective (𝓞 K) K
  rw [map_mul,map_neg,map_ofNat]
  exact hx

theorem poly_inj : Function.Injective poly := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  have hv := congrArg (algebraMap (𝓞 K) K) h
  simp only [poly,map_add,map_mul,map_pow,map_intCast,
    show algebraMap (𝓞 K) K α = z from rfl] at hv
  let q : ℚ[X] := C ((a:ℚ)-d) + C ((b:ℚ)-e) * X + C ((c:ℚ)-f) * X^2
  have he : aeval z q = 0 := by
    simp only [q,map_add,map_mul,map_pow,aeval_X,map_sub,map_intCast]
    linear_combination hv
  have hq : q = 0 := by
    by_contra h0
    rw [eval_mk, AdjoinRoot.mk_eq_zero] at he
    have hle := natDegree_le_of_dvd he h0
    rw [deg_F] at hle
    have hlt : q.natDegree ≤ 2 := by unfold q; compute_degree!
    omega
  have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) hq
  have h1 := congrArg (fun p : ℚ[X] => p.coeff 1) hq
  have h2 := congrArg (fun p : ℚ[X] => p.coeff 2) hq
  simp only [q,coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow,coeff_zero] at h0 h1 h2
  norm_num [sub_eq_zero] at h0 h1 h2
  simp [h0,h1,h2]

abbrev R4 := Triple (ZMod 4)

def red (x : Triple ℤ) : R4 := (x.1,x.2.1,x.2.2)

theorem red_prod (x y : Triple ℤ) : red (prod x y) = prod (red x) (red y) := by
  simp [red,prod]

def squares : Fin 8 → R4 := ![
  (0,0,0),(0,3,1),(0,0,1),(2,1,2),(1,0,0),(1,3,3),(1,2,1),(3,3,0)]

private theorem sq_table : ∀ x : R4, ∃ i : Fin 8, prod x x = squares i := by
  decide +kernel

theorem red_square (x y : Triple ℤ) (u : 𝓞 K) (h : poly x = poly y * u^2) :
    ∃ i : Fin 8, red x = prod (red y) (squares i) := by
  obtain ⟨v,hv⟩ := repr23 u
  let k : Triple ℤ := (-23,0,0)
  have hk : poly k = -23 := by simp [k,poly]
  have he : prod x (prod k k) = prod y (prod v v) := by
    apply poly_inj
    rw [← poly_prod,← poly_prod,← poly_prod,← poly_prod,h,hk,← hv]
    ring
  have hr := congrArg red he
  simp only [red_prod] at hr
  have h4 : prod (red k) (red k) = (1,0,0) := by decide +kernel
  obtain ⟨i,hi⟩ := sq_table (red v)
  rw [h4,hi] at hr
  exact ⟨i, (show prod (red x) (1,0,0) = red x by simp [prod]).symm.trans hr⟩

end X23
end

noncomputable section

namespace X23
open NumberField

def eta : (𝓞 K)ˣ where
  val := -α
  inv := α^2-1
  val_inv := by linear_combination -cubic
  inv_val := by linear_combination -cubic

def unitLabel (p : Bool × Bool) : (𝓞 K)ˣ :=
  (if p.1 then -1 else 1) * (if p.2 then eta else 1)

def tag (i : Bool) : Triple ℤ := if i then (0,-1,0) else (1,0,0)

def signedTag (p : Bool × Bool) : Triple ℤ :=
  if p.1 then -(tag p.2) else tag p.2

theorem eval_unitLabel (p : Bool × Bool) : poly (signedTag p) = (unitLabel p : 𝓞 K) := by
  rcases p with ⟨s,i⟩
  cases s <;> cases i <;> simp [unitLabel,signedTag,tag,poly,eta]

private theorem lab_table : ∀ p q : Bool × Bool, ∀ j : Fin 8,
    red (signedTag q) = prod (red (signedTag p)) (squares j) → p = q := by
  decide +kernel

private theorem unitLabel_inj :
    Function.Injective (fun p => (unitLabel p : Units.modPow (𝓞 K) 2)) := by
  intro p q he
  obtain ⟨w,hw⟩ := QuotientGroup.eq.mp he
  change w^2 = (unitLabel p)⁻¹ * unitLabel q at hw
  have h : unitLabel q = unitLabel p * w^2 := by rw [hw, mul_inv_cancel_left]
  have heq : poly (signedTag q) = poly (signedTag p) * (w:𝓞 K)^2 := by
    rw [eval_unitLabel,eval_unitLabel,h,Units.val_mul,Units.val_pow_eq_pow_val]
  obtain ⟨j,hj⟩ := red_square _ _ _ heq
  exact lab_table p q j hj

/-- The four distinct residues exhaust the quotient of the unit group by squares. -/
theorem unit_decomp (u : (𝓞 K)ˣ) :
    ∃ i : Bool, ∃ v : 𝓞 K, (u:𝓞 K) = (if i then -α else 1) * v^2 ∨
      (u:𝓞 K) = -((if i then -α else 1) * v^2) := by
  classical
  haveI : Finite (Units.modPow (𝓞 K) 2) :=
    Nat.finite_of_card_ne_zero (by rw [sqIndex]; decide)
  letI : Fintype (Units.modPow (𝓞 K) 2) := Fintype.ofFinite _
  let f (p : Bool × Bool) := (unitLabel p : Units.modPow (𝓞 K) 2)
  have hbij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨unitLabel_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card (α := Units.modPow (𝓞 K) 2),sqIndex]
    simp
  obtain ⟨p,hp⟩ := hbij.2 (u : Units.modPow (𝓞 K) 2)
  obtain ⟨w,hw⟩ := QuotientGroup.eq.mp hp
  change w^2 = (unitLabel p)⁻¹ * u at hw
  have he : u = unitLabel p * w^2 := by rw [hw,mul_inv_cancel_left]
  refine ⟨p.2,w,?_⟩
  rw [he,Units.val_mul,Units.val_pow_eq_pow_val]
  rcases p with ⟨s,i⟩
  cases s <;> cases i <;> simp [unitLabel,eta]

theorem ideal_decomp (t : 𝓞 K) (e : Bool) (J : Ideal (𝓞 K))
    (ht : Ideal.span {t} = Ideal.span {if e then α+3 else 1} * J^2) :
    ∃ i : Bool, ∃ v : 𝓞 K,
      t = (if i then -α else 1) * (if e then α+3 else 1) * v^2 ∨
      t = -((if i then -α else 1) * (if e then α+3 else 1) * v^2) := by
  letI : IsPrincipalIdealRing (𝓞 K) := principal
  rw [← J.span_singleton_generator, Ideal.span_singleton_pow,
    Ideal.span_singleton_mul_span_singleton] at ht
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp ht.symm
  obtain ⟨i,v,h⟩ := unit_decomp u
  refine ⟨i,Submodule.IsPrincipal.generator J * v,?_⟩
  rw [← hu]
  rcases h with h|h
  · left; rw [h]; ring
  · right; rw [h]; ring

end X23
end

noncomputable section

namespace X23

open NumberField

def label (e i : Bool) : Triple ℤ :=
  prod (tag i) (if e then (3,1,0) else (1,0,0))

theorem label_eval (e i : Bool) :
    poly (label e i) = (if i then -α else 1) * (if e then α+3 else 1) := by
  rw [label,← poly_prod]
  cases e <;> cases i <;> simp [tag,poly,add_comm]

def atBeta {A : Type} [CommRing A] (x : Triple A) : Triple A :=
  (x.1 + 2*x.2.1 + 10*x.2.2, -3*x.2.1-19*x.2.2, x.2.1+14*x.2.2)

theorem beta_eval (a b c : ℤ) :
    (a:𝓞 K) + b * β + c * β^2 = poly (atBeta (a,b,c)) := by
  unfold poly atBeta β
  push_cast
  linear_combination ((c:𝓞 K)*(α-6)) * cubic

theorem beta_red (x : Triple ℤ) : red (atBeta x) = atBeta (red x) := by
  simp [red,atBeta]

def Good (x : R4) : Prop :=
  x = (0,0,1) ∨ x = (0,3,1) ∨ x = (1,0,0) ∨ x = (1,2,1) ∨
  x = (1,3,3) ∨ x = (2,1,2) ∨ x = (3,3,0)

instance (x : R4) : Decidable (Good x) := by unfold Good; infer_instance

private def modTag (e i : Bool) (r : Fin 8) : R4 := prod (red (label e i)) (squares r)

private theorem pair_table : ∀ e i j : Bool, ∀ r s : Fin 8,
    modTag e i r ≠ (0,0,0) → atBeta (modTag e i r) = modTag e j s →
    i = e ∧ j = e ∧ Good (if e then -(modTag e i r) else modTag e i r) := by
  decide +kernel

theorem pair_residues (a b c : ℤ) (hprim : ¬(2∣a ∧ 2∣b ∧ 2∣c))
    (e i j : Bool) (u v : 𝓞 K)
    (ha : (a:𝓞 K)+b*α+c*α^2 = (if i then -α else 1)*(if e then α+3 else 1)*u^2)
    (hb : (a:𝓞 K)+b*β+c*β^2 = (if j then -α else 1)*(if e then α+3 else 1)*v^2) :
    i = e ∧ j = e ∧ Good (if e then -red (a,b,c) else red (a,b,c)) := by
  have he : poly (a,b,c) = poly (label e i)*u^2 := by rw [label_eval]; exact ha
  rw [beta_eval,← label_eval] at hb
  obtain ⟨r,hr⟩ := red_square _ _ _ he
  obtain ⟨s,hs⟩ := red_square _ _ _ hb
  rw [beta_red,hr] at hs
  have ne : red (a,b,c) ≠ (0,0,0) := by
    intro hz
    simp only [red,Prod.mk.injEq] at hz
    have even (x : ℤ) (h : (x : ZMod 4) = 0) : 2 ∣ x := by
      have hv := (CharP.intCast_eq_zero_iff (ZMod 4) 4 x).mp h
      exact dvd_trans (show (2:ℤ) ∣ 4 by decide) hv
    exact hprim ⟨even a hz.1,even b hz.2.1,even c hz.2.2⟩
  rw [hr] at ne ⊢
  exact pair_table e i j r s ne hs

theorem classify_pair (a b c : ℤ) (hprim : ¬(2∣a ∧ 2∣b ∧ 2∣c))
    (e i j : Bool) (u v : 𝓞 K)
    (ha : (a:𝓞 K)+b*α+c*α^2 = (if i then -α else 1)*(if e then α+3 else 1)*u^2)
    (hb : (a:𝓞 K)+b*β+c*β^2 = (if j then -α else 1)*(if e then α+3 else 1)*v^2) :
    i = e ∧ j = e := by
  obtain ⟨h,k,_⟩ := pair_residues a b c hprim e i j u v ha hb
  exact ⟨h,k⟩

theorem square23 : (6-2*α-9*α^2)^2 = 23*(-α)*(α+3) := by
  linear_combination (81*α+36) * cubic

theorem clear_class (e : Bool) (u : 𝓞 K) :
    IsSquare ((if e then 23 else 1) * ((if e then -α else 1) *
      (if e then α+3 else 1) * u^2)) := by
  cases e
  · exact ⟨u,by simp [sq]⟩
  · refine ⟨(6-2*α-9*α^2)*u,?_⟩
    simp only [ite_true]
    linear_combination -(u^2) * square23

theorem pair_squares (a b c : ℤ) (hprim : ¬(2∣a ∧ 2∣b ∧ 2∣c))
    (e i j : Bool) (u v : 𝓞 K)
    (ha : (a:𝓞 K)+b*α+c*α^2 = (if i then -α else 1)*(if e then α+3 else 1)*u^2)
    (hb : (a:𝓞 K)+b*β+c*β^2 = (if j then -α else 1)*(if e then α+3 else 1)*v^2) :
    IsSquare ((if e then 23 else 1) * ((a:𝓞 K)+b*α+c*α^2)) ∧
    IsSquare ((if e then 23 else 1) * ((a:𝓞 K)+b*β+c*β^2)) := by
  obtain ⟨hi,hj⟩ := classify_pair a b c hprim e i j u v ha hb
  rw [ha,hb,hi,hj]
  exact ⟨clear_class e u,clear_class e v⟩

end X23
end

/- The minimal-denominator argument adapts MazurThirteenRationalLocus.EvenIdeal
to two sextics in the same cubic field and permits the prime α + 3. -/

noncomputable section
namespace X23

open Polynomial NumberField
open scoped nonZeroDivisors

def sextic (t : Bool) : ℤ[X] :=
  (X^3-X+1)*(if t then 209*X^3-580*X^2+399*X-107 else X^3-8*X^2+3*X-7)

theorem norm_tau : Algebra.norm ℤ (α+3) = 23 := by
  have he : AdjoinRoot.mk F (X + C 3) = (algebraMap (𝓞 K) K) (α+3) := by
    rw [← eval_mk]
    simp only [map_add, aeval_X, map_ofNat,
      show algebraMap (𝓞 K) K α = z from rfl]
  apply RingHom.injective_int (algebraMap ℤ ℚ)
  rw [← Algebra.norm_localization (Sₘ := K) ℤ (nonZeroDivisors ℤ),← he]
  refine (AdjoinRoot.norm_mk_eq_resultant monic_F (X+C 3)).trans ?_
  rw [natDegree_X_add_C,resultant_X_add_C_right _ _ _ le_rfl,deg_F]
  norm_num [F]

theorem prime_tau : Prime (α+3) := by
  refine Ideal.prime_of_irreducible_absNorm_span ?_
  rw [Nat.irreducible_iff_prime, Ideal.absNorm_span_singleton,norm_tau]
  decide

namespace Lift
open X13 (Form rat)
open X13.LocalSquare (cancel_const divides_when_reduction_zero primitive_mod residue_dvd
  cast_eval map_eval)

theorem denominator {u L V f : ℚ[X]} (hc : IsCoprime u L) (he : u ∣ L^2*f - V^2) :
    ∃ v, u ∣ f - v^2 := by
  obtain ⟨a,b,h⟩ := hc
  obtain ⟨w,hw⟩ := he
  refine ⟨b*V, b^2*w + a*(1+b*L)*f, ?_⟩
  linear_combination b^2*hw - (1+b*L)*f*h

variable (f : ℤ[X])

def Admissible (u : ℤ[X]) (n : ℕ) : Prop :=
  0 < n ∧ ∃ v : ℤ[X], u ∣ (n:ℤ[X])^2 * f - v^2

theorem admissible_exists {u : ℤ[X]} {v : ℚ[X]} (hu : Form u) (h : rat u ∣ rat f - v^2) :
    ∃ n, Admissible f u n := by
  obtain ⟨w,hw⟩ := h
  let V := IsLocalization.integerNormalization ℤ⁰ v
  obtain ⟨a,ha,he⟩ := IsLocalization.integerNormalization_spec ℤ⁰ v
  have hv : V.map (Int.castRingHom ℚ) = (a:ℚ[X])*v := by
    rw [← zsmul_eq_mul]
    exact he
  refine ⟨a.natAbs,Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero ha),V,?_⟩
  rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hu.1]
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast,
    Polynomial.map_pow,hv]
  change rat u ∣ (a.natAbs:ℚ[X])^2 * rat f - ((a:ℚ[X])*v)^2
  have hn : (a.natAbs:ℚ[X])^2 = (a:ℚ[X])^2 := by
    rw [sq,sq,← Nat.cast_mul,← Int.cast_natCast,Int.natAbs_mul_self,Int.cast_mul]
  rw [hn]
  exact ⟨(a:ℚ[X])^2*w,by linear_combination (a:ℚ[X])^2 * hw⟩

theorem descend {u v : ℤ[X]} {p m : ℕ}
    (hu : u.IsPrimitive) (hp : p ≠ 0) (hm : 0 < m)
    (hv : u ∣ ((p*m:ℕ):ℤ[X])^2 * f - v^2)
    (hd : u.map (Int.castRingHom (ZMod p)) ∣ v.map (Int.castRingHom (ZMod p))) :
    Admissible f u m := by
  obtain ⟨q,hq⟩ := hd
  obtain ⟨Q,rfl⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p))
    (fun _ => ZMod.intCast_surjective _) q
  have hz : (v-u*Q).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub,Polynomial.map_mul,hq,sub_self]
  obtain ⟨V,hV⟩ := divides_when_reduction_zero hz
  refine ⟨hm,V,cancel_const hu hp ?_⟩
  obtain ⟨w,hw⟩ := hv
  refine ⟨w+2*v*Q-u*Q^2,?_⟩
  rw [Nat.cast_mul] at hw
  linear_combination hw + (v-u*Q+p*V)*hV

theorem exclude_denominator {L : Type*} [Field L] {x : L}
    {n : ℕ} {u v w : ℤ[X]} (hu : Form u) (hn : 0 < n)
    (hmin : ∀ m : ℕ, Admissible f u m → n ≤ m)
    (he : (n:ℤ[X])^2 * f - v^2 = u*w)
    (eu : aeval x u = 0) (ew : aeval x w = 0) : (n:L) ≠ 0 := by
  intro h0
  let p := ringChar L
  have hpn : p ∣ n := (ringChar.spec L n).mp h0
  have hp : p.Prime := by
    rcases CharP.char_is_prime_or_zero L p with h|h
    · exact h
    rw [h,zero_dvd_iff] at hpn
    omega
  let _ : Fact p.Prime := ⟨hp⟩
  let red := Int.castRingHom (ZMod p)
  have hpred : (n:(ZMod p)[X]) = 0 := by
    rw [← C_eq_natCast,(CharP.cast_eq_zero_iff (ZMod p) p _).mpr hpn,map_zero]
  have he' : (v.map red)^2 + u.map red * w.map red = 0 := by
    have hm := congrArg (Polynomial.map red) he
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_pow,Polynomial.map_natCast,hpred] at hm
    linear_combination -hm
  have hmod : u.map red ∣ v.map red := by
    apply residue_dvd (eval₂RingHom (ZMod.castHom (dvd_refl p) L) x)
      (primitive_mod hu.1 hp) (natDegree_map_le.trans hu.2) he'
    · exact (cast_eval x u).trans eu
    · exact (cast_eval x w).trans ew
  obtain ⟨m,rfl⟩ := hpn
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hless : m < p*m := by
    have e := Nat.mul_lt_mul_of_pos_right hp.one_lt hm
    simpa only [one_mul] using e
  exact hless.not_ge (hmin m (descend f hu.1 hp.ne_zero hm ⟨w,he⟩ hmod))

theorem two_exclusion {L : Type*} [Field L] {x : L} (h2 : (2:L) = 0)
    (hx : x^3 - x + 1 = 0) {u : ℤ[X]} (hu : Form u) (eu : aeval x u = 0) : False := by
  let _ : CharP L 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
  let c : (ZMod 2)[X] := X^3-X+1
  have hd : c.natDegree = 3 := by unfold c; compute_degree!
  have hi : Irreducible c := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hd]; decide
    intro z
    simp only [IsRoot,c,eval_add,eval_sub,eval_one,eval_pow,eval_X]
    fin_cases z <;> decide
  let U := u.map (Int.castRingHom (ZMod 2))
  have hnd : ¬ c ∣ U := by
    intro h
    have h1 := natDegree_le_of_dvd h (primitive_mod hu.1 Nat.prime_two)
    have h2' : U.natDegree ≤ 2 := natDegree_map_le.trans hu.2
    omega
  have hcop : IsCoprime c U := (hi.isCoprime_or_dvd U).resolve_right hnd
  let e := eval₂RingHom (ZMod.castHom (dvd_refl 2) L) x
  have hU : e U = 0 := (cast_eval x u).trans eu
  have hC : e c = 0 := by
    have hX : e X = x := eval₂_X _ _
    simpa only [c,map_add,map_sub,map_pow,map_one,hX] using hx
  have he := hcop.map e
  rw [hC,hU] at he
  exact not_isCoprime_zero_zero he

theorem singular_point (t : Bool) {L : Type*} [Field L] {x : L}
    (h2 : (2:L) ≠ 0) (hx : x^3 - x + 1 = 0)
    (hd : aeval x (derivative (sextic t)) = 0) :
    x + 3 = 0 ∨ ((23:L) = 0 ∧ x = -10) := by
  let g : ℤ[X] := if t then 209*X^3-580*X^2+399*X-107 else X^3-8*X^2+3*X-7
  change aeval x (derivative ((X^3-X+1)*g)) = 0 at hd
  have ht : (3*x^2-1) * aeval x g = 0 := by
    rw [derivative_mul] at hd
    norm_num [derivative_pow, hx, map_ofNat] at hd
    exact mul_eq_zero.mpr hd
  rcases mul_eq_zero.mp ht with h|h
  · right
    have ha : 2*x-3 = 0 := by linear_combination x*h - 3*hx
    have hp : (23:L) = 0 := by linear_combination 4*h - (6*x+9)*ha
    refine ⟨hp,sub_eq_zero.mp ?_⟩
    apply (mul_eq_zero.mp (show 2*(x - -10) = 0 by linear_combination ha + hp)).resolve_left h2
  left
  cases t
  · norm_num [g,map_ofNat] at h
    have he : 2^2 * (x+3) = 0 := by
      linear_combination (-x^2+8*x-2)*hx + (x^2-2)*h
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ h2)
  · norm_num [g,map_ofNat] at h
    apply eq_zero_of_pow_eq_zero (n:=3)
    by_cases hp : (23:L) = 0
    · have he : 2*(x+3)^3 = 0 := by
        linear_combination h + (-9*x^3+26*x^2-15*x+7)*hp
      exact (mul_eq_zero.mp he).resolve_left h2
    · have he : (2^2*23)*(x+3)^3 = 0 := by
        linear_combination (-9196*x^2+19459*x-1689)*hx + (44*x^2+29*x-39)*h
      exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (pow_ne_zero _ h2) hp)

theorem div23 {L : Type*} [Field L] (hp : (23:L) = 0) {P : ℤ[X]}
    (h : aeval (-10:L) P = 0) : (23:ℤ) ∣ eval (-10) P := by
  let _ : CharP L 23 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 23)).mpr
    (by simpa using hp)
  have he : ((eval (-10) P:ℤ):L) = 0 := by
    have he := eval₂_at_apply (p:=P) (Int.castRingHom L) (-10)
    rw [show (Int.castRingHom L) (-10) = -10 by norm_num] at he
    exact he.symm.trans h
  simpa using (CharP.intCast_eq_zero_iff L 23 _).mp he

theorem lift23 (t : Bool) {L : Type*} [Field L]
    {n : ℕ} {u v w : ℤ[X]} (h23 : (23:L)=0) (hn : (n:L) ≠ 0)
    (he : (n:ℤ[X])^2*sextic t-v^2=u*w)
    (hu : aeval (-10:L) u = 0) (hv : aeval (-10:L) v = 0)
    (hw : aeval (-10:L) w = 0) : False := by
  obtain ⟨a,ha⟩ := div23 h23 hu
  obtain ⟨b,hb⟩ := div23 h23 hv
  obtain ⟨c,hc⟩ := div23 h23 hw
  let m : ℤ := if t then 11657171 else 78991
  have hm : eval (-10) (sextic t) = (23:ℤ) * m := by
    cases t <;> norm_num [sextic,m]
  have hm' : ¬ (23:ℤ) ∣ m := by cases t <;> decide +kernel
  have h := congrArg (eval (-10:ℤ)) he
  rw [eval_sub,eval_mul,eval_pow,eval_natCast,eval_pow,eval_mul,ha,hb,hc,hm] at h
  have hd : (23:ℤ) ∣ (n:ℤ)^2*m := ⟨b^2+a*c,by linarith only [h]⟩
  have hp : Prime (23:ℤ) := by norm_num
  have hn' := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd hd).resolve_right hm')
  obtain ⟨q,hq⟩ := hn'
  apply hn
  have hh := congrArg (fun z : ℤ => (z:L)) hq
  push_cast at hh
  rw [hh,h23,zero_mul]

theorem common (t : Bool) {L : Type*} [Field L] {x : L}
    {n : ℕ} {u v w : ℤ[X]} (hu : Form u) (hn : 0 < n)
    (hmin : ∀ m : ℕ, Admissible (sextic t) u m → n ≤ m)
    (he : (n:ℤ[X])^2 * sextic t - v^2 = u*w)
    (hx : x^3 - x + 1 = 0) (eu : aeval x u = 0) (ew : aeval x w = 0) :
    x+3 = 0 := by
  have hdn := exclude_denominator _ hu hn hmin he eu ew
  have h0 : aeval x (sextic t) = 0 := by
    simp only [sextic,map_mul,map_add,map_sub,map_pow,aeval_X,map_one,hx,zero_mul]
  have ev : aeval x v = 0 := by
    have hh := congrArg (aeval x) he
    simp only [map_sub,map_pow,map_mul,h0,eu,mul_zero,zero_sub,
      zero_mul,neg_eq_zero,sq_eq_zero_iff] at hh
    exact hh
  have hx' : aeval x (derivative (sextic t)) = 0 := by
    have hd := congrArg derivative he
    rw [map_sub,derivative_mul,derivative_mul,derivative_pow,derivative_pow] at hd
    have hv := congrArg (aeval x) hd
    simp only [show (2:ℕ)-1=1 by decide,pow_one,map_sub,map_mul,
      map_add,map_natCast,map_pow,eu,ev,ew,h0,mul_zero,zero_mul,
      zero_add,sub_zero] at hv
    exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ hdn)
  have h2 : (2:L) ≠ 0 := fun h => two_exclusion h hx hu eu
  rcases singular_point t h2 hx hx' with hh|⟨h23,rfl⟩
  · exact hh
  · exact (lift23 t h23 hdn he eu ev ew).elim

theorem from_square {x y z : 𝓞 K} (he : x*y=z^2)
    (hm : ∀ (M : Ideal (𝓞 K)), M.IsMaximal → x ∈ M → y ∈ M → α+3 ∈ M) :
    ∃ e : Bool, ∃ ε : (𝓞 K)ˣ, ∃ w : 𝓞 K, x = (ε:𝓞 K)*(if e then α+3 else 1)*w^2 := by
  let _ : IsPrincipalIdealRing (𝓞 K) := principal
  by_cases h0 : x = 0
  · exact ⟨false,1,0,by simp [h0]⟩
  let k := multiplicity (α+3) x
  obtain ⟨a,ha,hnd⟩ := (FiniteMultiplicity.of_prime_left prime_tau h0).exists_eq_pow_mul_and_not_dvd
  change x = (α+3)^k*a at ha
  have hcop : IsCoprime a ((α+3)^k*y) := by
    rw [← Ideal.isCoprime_span_singleton_iff,Ideal.isCoprime_iff_sup_eq]
    by_contra h
    obtain ⟨M,hM,hsub⟩ := Ideal.exists_le_maximal _ h
    have ham : a ∈ M := (Ideal.span_singleton_le_iff_mem M).mp (le_sup_left.trans hsub)
    have hym : (α+3)^k*y ∈ M := (Ideal.span_singleton_le_iff_mem M).mp (le_sup_right.trans hsub)
    have hpm : α+3 ∈ M := by
      rcases hM.isPrime.mem_or_mem hym with h|h
      · exact hM.isPrime.mem_of_pow_mem _ h
      · exact hm M hM (ha.symm ▸ M.mul_mem_left _ ham) h
    have ht := ((Ideal.span_singleton_prime prime_tau.ne_zero).mpr prime_tau).isMaximal
      (by simp [prime_tau.ne_zero])
    have hEq := ht.eq_of_le hM.ne_top ((Ideal.span_singleton_le_iff_mem M).mpr hpm)
    rw [← hEq] at ham
    exact hnd (Ideal.mem_span_singleton.mp ham)
  have he' : a*((α+3)^k*y)=z^2 := by rw [← mul_assoc,mul_comm a,← ha,he]
  obtain ⟨w,ε,hw⟩ := exists_associated_pow_of_mul_eq_pow' hcop he'
  refine ⟨decide (k % 2 = 1), ε, (α+3)^(k/2)*w,?_⟩
  have hk : (α+3)^k = (if decide (k % 2=1) then α+3 else 1) * ((α+3)^(k/2))^2 := by
    rw [← pow_mul]
    by_cases hmod : k % 2 = 1
    · rw [if_pos (by simp [hmod]), ← pow_succ']
      congr 1
      omega
    · rw [if_neg (by simp [hmod]), one_mul]
      congr 1
      omega
  rw [ha,hk,← hw]
  ring

end Lift

open X13 (Form rat)
open X13.LocalSquare (map_eval)

theorem descent (t : Bool) (u : ℤ[X]) (V L : ℚ[X])
    (hu : u.IsPrimitive) (hd : u.natDegree ≤ 2)
    (hc : IsCoprime (rat u) L) (he : rat u ∣ L^2 * rat (sextic t) - V^2) :
    ∃ e : Bool, ∃ ε : (𝓞 K)ˣ, ∃ w : 𝓞 K,
      aeval α u = (ε:𝓞 K)*(if e then α+3 else 1)*w^2 := by
  classical
  obtain ⟨v,hv⟩ := Lift.denominator hc he
  have hform : Form u := ⟨hu,hd⟩
  have H := Lift.admissible_exists (sextic t) hform hv
  obtain ⟨hn,A,B,hAB⟩ := Nat.find_spec H
  have h0 : aeval α (sextic t) = 0 := by
    simp only [sextic,map_mul,map_add,map_sub,map_pow,aeval_X,map_one,cubic,zero_mul]
  have hprod : aeval α u * -aeval α B = (aeval α A)^2 := by
    have h := congrArg (aeval α) hAB
    simp only [map_sub,map_pow,map_mul,h0,mul_zero,zero_sub] at h
    rw [mul_neg,← h,neg_neg]
  refine Lift.from_square hprod ?_
  intro M hM huM hbM
  let _ : Field (𝓞 K ⧸ M) := Ideal.Quotient.field M
  let q := Ideal.Quotient.mk M
  have hx : (q α)^3 - q α + 1 = 0 := by
    simpa only [map_add,map_sub,map_pow,map_one,map_zero] using congrArg q cubic
  have e1 : aeval (q α) u = 0 := (map_eval α q _).trans (Ideal.Quotient.eq_zero_iff_mem.mpr huM)
  have e2 : aeval (q α) B = 0 := (map_eval α q _).trans
    (Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa using M.neg_mem hbM))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_add,map_ofNat]
  exact Lift.common t hform hn (fun _ h => Nat.find_min' H h) hAB hx e1 e2

end X23
end

noncomputable section

namespace X23
open NumberField Polynomial

def transform (a b c : ℤ) : ℤ[X] :=
  C a*(X+3)^2 + C b*(5-6*X)*(X+3) + C c*(5-6*X)^2

theorem beta_transform : β*(α+3) = 5-6*α := by
  unfold β
  linear_combination cubic

theorem eval_transform (a b c : ℤ) :
    aeval α (transform a b c) = (α+3)^2 * ((a:𝓞 K) + b*β + c*β^2) := by
  simp only [transform,map_add,map_mul,map_sub,map_pow,map_ofNat,aeval_X,
    aeval_C,algebraMap_int_eq,Int.coe_castRingHom,← beta_transform]
  ring

theorem content_transform (a b c : ℤ) (hu : (C a+C b*X+C c*X^2).IsPrimitive) :
    (transform a b c).content ∣ (23:ℤ)^2 := by
  let t := transform a b c
  let d := t.content
  let A := 9*a+15*b+25*c
  let B := 6*a-13*b-60*c
  let D := a-6*b+36*c
  have he : t = C A + C B*X + C D*X^2 := by
    simp only [t,transform,A,B,D,map_add,map_sub,map_mul,map_ofNat]
    ring
  have hd : C d ∣ t := C_content_dvd t
  rw [he,C_dvd_iff_dvd_coeff] at hd
  have ha := hd 0
  have hb := hd 1
  have hc := hd 2
  simp only [coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow] at ha hb hc
  norm_num at ha hb hc
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨z,hz⟩ := hc
  have e1 : 23^2*a = d*(36*x+30*y+25*z) := by
    unfold A at hx; unfold B at hy; unfold D at hz
    linear_combination 36*hx + 30*hy + 25*hz
  have e2 : 23^2*b = d*(12*x-13*y-30*z) := by
    unfold A at hx; unfold B at hy; unfold D at hz
    linear_combination 12*hx - 13*hy - 30*hz
  have e3 : 23^2*c = d*(x-3*y+9*z) := by
    unfold A at hx; unfold B at hy; unfold D at hz
    linear_combination hx - 3*hy + 9*hz
  have hprod : C d ∣ C ((23:ℤ)^2) * (C a+C b*X+C c*X^2) := by
    refine ⟨C (36*x+30*y+25*z) + C (12*x-13*y-30*z)*X + C (x-3*y+9*z)*X^2,?_⟩
    simp only [mul_add, ← mul_assoc,← C_mul,e1,e2,e3]
  have h := dvd_content_iff_C_dvd.mpr hprod
  rw [content_C_mul,hu.content_eq_one,mul_one] at h
  exact h.trans (normalize_associated _).dvd

namespace Move

def Allowed (x : 𝓞 K) : Prop :=
  ∃ e : Bool, ∃ ε : (𝓞 K)ˣ, ∃ w : 𝓞 K,
    x = (ε:𝓞 K) * (if e then α+3 else 1) * w^2

theorem Allowed.mul {x y : 𝓞 K} (hx : Allowed x) (hy : Allowed y) : Allowed (x*y) := by
  obtain ⟨i,ε,r,rfl⟩ := hx
  obtain ⟨j,δ,s,rfl⟩ := hy
  refine ⟨xor i j,ε*δ, (if i && j then α+3 else 1)*r*s,?_⟩
  rw [Units.val_mul]
  cases i <;> cases j <;> simp <;> ring

theorem Allowed.unit {x : 𝓞 K} (h : IsUnit x) : Allowed x := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨false,u,1,by simp⟩

theorem twentythree : Allowed 23 := by
  have hunit : IsUnit (-α) :=
    isUnit_iff_exists_inv.mpr ⟨α^2-1, by linear_combination -cubic⟩
  obtain ⟨ε,hε⟩ := hunit
  refine ⟨true,(ε^3)⁻¹,3-2*α,?_⟩
  apply mul_left_cancel₀ (ε^3).ne_zero
  rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    one_mul,Units.val_pow_eq_pow_val,hε]
  simp only [ite_true]
  linear_combination -27*cubic

theorem Allowed.pow23 (d : ℤ) (h : d ∣ (23:ℤ)^2) : Allowed (d : 𝓞 K) := by
  obtain ⟨k,_,hk⟩ := (dvd_prime_pow (show Prime (23:ℤ) by norm_num) 2).mp h
  obtain ⟨ε,hε⟩ := hk.symm
  rw [← hε, Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  refine Allowed.mul ?_ (Allowed.unit (ε.isUnit.map (Int.castRingHom (𝓞 K))))
  suffices ∀ m : ℕ, Allowed (23^m) from this k
  intro m
  induction m with
  | zero => rw [pow_zero]; exact Allowed.unit isUnit_one
  | succ m ih => rw [pow_succ]; exact ih.mul twentythree

theorem cancel_tau {x : 𝓞 K} (h : Allowed ((α+3)^2*x)) : Allowed x := by
  obtain ⟨e,ε,r,hr⟩ := h
  have he : ¬(α+3) ∣ (ε : 𝓞 K) :=
    fun hv => prime_tau.not_isUnit (isUnit_of_dvd_unit hv ε.isUnit)
  have hd : (α+3) ∣ r^2 := by
    apply (prime_tau.dvd_or_dvd (a:=(ε:𝓞 K)) (b:=r^2) ?_).resolve_left he
    cases e
    · simp only [Bool.false_eq_true, ↓reduceIte,mul_one] at hr
      exact ⟨(α+3)*x, by rw [← hr,sq,mul_assoc]⟩
    · refine ⟨x,?_⟩
      apply mul_left_cancel₀ prime_tau.ne_zero
      simp only [ite_true] at hr
      linear_combination -hr
  obtain ⟨v,hv⟩ := prime_tau.dvd_of_dvd_pow hd
  refine ⟨e,ε,v,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 prime_tau.ne_zero)
  rw [hr,hv]
  ring

end Move

open X13 (rat)

theorem descent_beta (a b c : ℤ) (V L : ℚ[X])
    (hu : (C a+C b*X+C c*X^2).IsPrimitive)
    (hc : IsCoprime (rat (transform a b c)) L)
    (he : rat (transform a b c) ∣ L^2 * rat (sextic true) - V^2) :
    ∃ e : Bool, ∃ ε : (𝓞 K)ˣ, ∃ w : 𝓞 K,
      (a:𝓞 K)+b*β+c*β^2 = (ε:𝓞 K)*(if e then α+3 else 1)*w^2 := by
  let t := transform a b c
  have hd : t.primPart.natDegree ≤ 2 := by
    rw [natDegree_primPart]
    unfold t transform
    compute_degree!
  have hf : rat t.primPart ∣ rat t := Polynomial.map_dvd _ t.primPart_dvd
  have hs : Move.Allowed (aeval α t.primPart) := descent true t.primPart V L
    t.isPrimitive_primPart hd (hc.of_isCoprime_of_dvd_left hf) (hf.trans he)
  apply Move.cancel_tau
  rw [← eval_transform]
  change Move.Allowed (aeval α t)
  rw [t.eq_C_content_mul_primPart,map_mul,aeval_C,algebraMap_int_eq]
  exact (Move.Allowed.pow23 _ (content_transform a b c hu)).mul hs

end X23
end

noncomputable section

namespace X23

open NumberField Polynomial

theorem norm_neg_one : Algebra.norm ℤ (-1 : 𝓞 K) = -1 := by
  have h := Algebra.norm_algebraMap (S:=𝓞 K) (-1:ℤ)
  rw [map_neg,map_one,NumberField.RingOfIntegers.rank,degree] at h
  norm_num at h
  exact h

theorem norm_negative_alpha : Algebra.norm ℤ (-α) = 1 := by
  have h := congrArg (Algebra.norm ℤ) square23
  rw [map_pow,map_mul,map_mul,norm_tau] at h
  have h23 : Algebra.norm ℤ (23 : 𝓞 K) = 23^3 := by
    simpa [NumberField.RingOfIntegers.rank,degree] using
      (Algebra.norm_natCast (S:=𝓞 K) ℤ 23)
  have hu : IsUnit (-α) := isUnit_iff_exists_inv.mpr ⟨α^2-1,by linear_combination -cubic⟩
  rcases Int.isUnit_iff.mp (hu.map (Algebra.norm ℤ)) with he|he
  · exact he
  · rw [h23,he] at h
    linarith only [h,sq_nonneg (Algebra.norm ℤ (6-2*α-9*α^2))]

namespace Matching

def value (s e i : Bool) (w : 𝓞 K) : 𝓞 K :=
  (if s then -1 else 1)*((if i then -α else 1)*(if e then α+3 else 1)*w^2)

def scalar (s e : Bool) : ℚ :=
  (if s then -1 else 1)*(if e then 23 else 1)

theorem label_norm (s e i : Bool) (w : 𝓞 K) :
    (Algebra.norm ℤ (value s e i w) : ℚ) =
      scalar s e * (Algebra.norm ℤ w : ℚ)^2 := by
  unfold scalar value
  simp only [map_mul,map_pow,apply_ite (Algebra.norm ℤ),norm_negative_alpha,
    norm_tau,norm_neg_one,map_one,ite_self,one_mul]
  cases s <;> cases e <;> push_cast <;> simp

theorem match_labels (s e t f : Bool) (x y : ℚ)
    (hn : scalar s e * x^2 * (scalar t f * y^2) ≠ 0)
    (hs : IsSquare (scalar s e * x^2 * (scalar t f * y^2))) :
    s = t ∧ e = f := by
  have hxy : x*y ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp h with h|h <;> simp [h] at hn
  obtain ⟨z,hz⟩ := hs
  have ht : IsSquare (scalar s e * scalar t f) := by
    refine ⟨z/(x*y),?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hxy hxy)]
    linear_combination hz
  cases s <;> cases e <;> cases t <;> cases f <;> norm_num [scalar] at ht <;> decide

theorem extract {x : 𝓞 K} (h : ∃ e : Bool, ∃ ε : (𝓞 K)ˣ, ∃ w : 𝓞 K,
    x = (ε:𝓞 K)*(if e then α+3 else 1)*w^2) :
    ∃ s e i : Bool, ∃ z : 𝓞 K, x = value s e i z := by
  obtain ⟨e,ε,w,hx⟩ := h
  obtain ⟨i,v,hv⟩ := unit_decomp ε
  rcases hv with hv|hv
  · refine ⟨false,e,i,w*v,?_⟩
    rw [hx,hv]
    cases i <;> cases e <;> simp [value] <;> ring
  · refine ⟨true,e,i,w*v,?_⟩
    rw [hx,hv]
    cases i <;> cases e <;> simp [value] <;> ring

end Matching

open Matching

/-- The norm condition matches the sign and the exponent of the exceptional prime.
The residue computation then matches the last unit square class. -/
theorem common_squares (a b c : ℤ) (hprim : ¬(2∣a ∧ 2∣b ∧ 2∣c))
    (ha : ∃ e : Bool, ∃ ε : (𝓞 K)ˣ, ∃ w : 𝓞 K,
      (a:𝓞 K)+b*α+c*α^2 = (ε:𝓞 K)*(if e then α+3 else 1)*w^2)
    (hb : ∃ e : Bool, ∃ ε : (𝓞 K)ˣ, ∃ w : 𝓞 K,
      (a:𝓞 K)+b*β+c*β^2 = (ε:𝓞 K)*(if e then α+3 else 1)*w^2)
    (hn : (Algebra.norm ℤ ((a:𝓞 K)+b*α+c*α^2) : ℚ) *
          (Algebra.norm ℤ ((a:𝓞 K)+b*β+c*β^2) : ℚ) ≠ 0)
    (hs : IsSquare ((Algebra.norm ℤ ((a:𝓞 K)+b*α+c*α^2) : ℚ) *
          (Algebra.norm ℤ ((a:𝓞 K)+b*β+c*β^2) : ℚ))) :
    ∃ d : ℤ, d ≠ 0 ∧ IsSquare ((d:𝓞 K)*((a:𝓞 K)+b*α+c*α^2)) ∧
      IsSquare ((d:𝓞 K)*((a:𝓞 K)+b*β+c*β^2)) := by
  obtain ⟨s,e,i,u,hx⟩ := extract ha
  obtain ⟨t,f,j,v,hy⟩ := extract hb
  rw [hx,hy,label_norm,label_norm] at hn hs
  obtain ⟨hst,hef⟩ := match_labels s e t f _ _ hn hs
  rw [← hst,← hef] at hy
  let k : ℤ := if s then -1 else 1
  let l : ℤ := if e then 23 else 1
  have hku : IsUnit k := by cases s <;> simp [k]
  have hl : (l:𝓞 K) = if e then 23 else 1 := by cases e <;> simp [l]
  have hk : ¬(2 ∣ k*a ∧ 2 ∣ k*b ∧ 2 ∣ k*c) := by
    cases s <;> simpa [k] using hprim
  have scale (x : 𝓞 K) : ((↑(k*a):𝓞 K) + ↑(k*b)*x + ↑(k*c)*x^2) =
      (k:𝓞 K)*((a:𝓞 K)+b*x+c*x^2) := by push_cast; ring
  have cancel (i : Bool) (z : 𝓞 K) : (k:𝓞 K)*value s e i z =
      (if i then -α else 1)*(if e then α+3 else 1)*z^2 := by
    cases s <;> simp [k,value]
  have h := pair_squares (k*a) (k*b) (k*c) hk e i j u v
    (by rw [scale,hx,cancel]) (by rw [scale,hy,cancel])
  refine ⟨l*k, mul_ne_zero (by cases e <;> simp [l]) hku.ne_zero,?_⟩
  rw [scale,scale] at h
  simpa only [Int.cast_mul,hl,mul_assoc] using h

end X23
end

noncomputable section
namespace Level23
open Polynomial

def tr (t : Bool) (w : ℚ[X]) : ℚ[X] :=
  if t then C (w.coeff 0) * (5 - 6*X)^2 + C (w.coeff 1) * (5 - 6*X) * (X+3) +
    C (w.coeff 2) * (X+3)^2
  else C (w.coeff 0) * X^2 + C (w.coeff 1) * X + C (w.coeff 2)

def sext (t : Bool) : ℚ[X] :=
  (X^3 - X + 1) * (if t then 209*X^3-580*X^2+399*X-107 else X^3-8*X^2+3*X-7)

private theorem denom_coprime (a b c d n u v r : ℚ[X])
    (hd : u*d+v*n=1) (hc : r*c=1) :
    IsCoprime (a*d^2+b*d*n+c*n^2) d := by
  refine ⟨r*v^2, r*(c*(d*u^2+2*u*v*n)-v^2*(a*d+b*n)), ?_⟩
  calc
    _ = r*c*(u*d+v*n)^2 := by ring
    _ = 1 := by rw [hd, hc, one_pow, one_mul]

private theorem tri_coeff (w : ℚ[X]) (hw : w.natDegree = 2) :
    w = C (w.coeff 0) + C (w.coeff 1)*X + C (w.coeff 2)*X^2 := by
  calc
    w = ∑ i ∈ Finset.range (w.natDegree + 1), C (w.coeff i) * X^i :=
      w.as_sum_range_C_mul_X_pow
    _ = _ := by rw [hw]; simp [Finset.sum_range_succ]

private theorem change_coord (w V T L S d n u v : ℚ[X])
    (hw : w.natDegree = 2) (h : w ∣ F-V^2)
    (hT : T = C (w.coeff 0)*d^2 + C (w.coeff 1)*d*n + C (w.coeff 2)*n^2)
    (hd : u*d + v*n = 1)
    (hf : L^2*S = (d^3-n^2*d+n^3)*(d^3-8*n*d^2+3*n^2*d-7*n^3)) :
    ∃ M : ℚ[X], T ∣ L^2*S - M^2 := by
  have hw2 : w.coeff 2 ≠ 0 := by
    rw [← hw, coeff_natDegree, leadingCoeff_ne_zero]
    intro e
    rw [e, natDegree_zero] at hw
    exact Nat.zero_ne_add_one _ hw
  have hc : C ((w.coeff 2)⁻¹) * C (w.coeff 2) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hw2, map_one]
  have hTc : IsCoprime T d := by
    rw [hT]
    exact denom_coprime _ _ _ _ _ _ _ _ hd hc
  obtain ⟨i,j,hij⟩ := hTc
  let I := Ideal.span ({T} : Set ℚ[X])
  let ρ := Ideal.Quotient.mk I
  have hρ : ρ T = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl T))
  have hj : ρ j * ρ d = 1 := by
    have h1 := congrArg ρ hij
    rw [map_add, map_mul, hρ, mul_zero, zero_add, map_mul, map_one] at h1
    exact h1
  let φ := ρ.comp (compRingHom (j*n))
  have hC (a : ℚ) : φ (C a) = ρ (C a) := by simp [φ]
  have hx : ρ d * φ X = ρ n := by
    have e : φ X = ρ (j*n) := by simp [φ]
    rw [e, map_mul, ← mul_assoc, mul_comm (ρ d), hj, one_mul]
  have hφ : φ w = 0 := by
    have hh : ρ (C (w.coeff 0))*ρ d^2 + ρ (C (w.coeff 1))*ρ d*ρ n +
        ρ (C (w.coeff 2))*ρ n^2 = 0 := by
      rw [hT, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow] at hρ
      exact hρ
    have hmul : (ρ d)^2 * φ w = 0 := by
      rw [tri_coeff w hw, map_add, map_add, map_mul, map_mul, map_pow, hC, hC, hC]
      rw [← hx] at hh
      convert hh using 1
      ring
    calc
      _ = (ρ j * ρ d)^2 * φ w := by rw [hj, one_pow, one_mul]
      _ = 0 := by rw [mul_pow, mul_assoc, hmul, mul_zero]
  have hV : φ F = (φ V)^2 := by
    obtain ⟨q,hq⟩ := h
    have hh := congrArg φ hq
    rw [map_sub, map_pow, map_mul, hφ, zero_mul, sub_eq_zero] at hh
    exact hh
  refine ⟨d^3 * V.comp (j*n), ?_⟩
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change ρ (L^2*S - (d^3 * V.comp (j*n))^2) = 0
  rw [map_sub, map_pow, map_mul ρ (d^3), map_pow, sub_eq_zero]
  change ρ (L^2*S) = (ρ d ^ 3 * φ V)^2
  calc
    _ = (ρ d)^6 * φ F := by
      rw [hf]
      simp only [F, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat]
      rw [← hx]
      ring
    _ = _ := by rw [hV]; ring

theorem shift (w V : ℚ[X]) (hw : w.natDegree = 2) (h : w ∣ F - V^2) (t : Bool) :
    ∃ L M : ℚ[X], IsCoprime (tr t w) L ∧ tr t w ∣ L^2 * sext t - M^2 := by
  cases t with
  | false =>
    obtain ⟨M,hM⟩ := change_coord w V (tr false w) 1 (sext false) X 1 0 1 hw h
      (by simp [tr]) (by ring) (by simp [sext])
    exact ⟨1, M, isCoprime_one_right, hM⟩
  | true =>
    have inv23 : C ((23 : ℚ)⁻¹) * 23 = 1 := by
      rw [← C_ofNat 23, ← map_mul, inv_mul_cancel₀ (by norm_num : (23 : ℚ) ≠ 0), map_one]
    obtain ⟨M,hM⟩ := change_coord w V (tr true w) 23 (sext true)
      (5-6*X) (X+3) (C ((23 : ℚ)⁻¹)) (C ((23 : ℚ)⁻¹)*6) hw h
      rfl (by rw [← inv23]; ring) (by simp [sext]; ring)
    exact ⟨23, M, ⟨0,C ((23 : ℚ)⁻¹), by rw [zero_mul,zero_add,inv23]⟩, hM⟩

end Level23
end

noncomputable section
namespace Level23
open Polynomial
open X13 (rat)

def intU (a b c : ℤ) (t : Bool) : ℤ[X] :=
  if t then X23.transform a b c else C a+C b*X+C c*X^2

private theorem intDegree (a b c : ℤ) (t : Bool) : (intU a b c t).natDegree ≤ 2 := by
  cases t with
  | false =>
    change (C a+C b*X+C c*X^2).natDegree ≤ 2
    compute_degree!
  | true =>
    change (X23.transform a b c).natDegree ≤ 2
    unfold X23.transform
    compute_degree!

private theorem intSe (t : Bool) : rat (X23.sextic t) = sext t := by
  cases t <;> simp [rat, X23.sextic, sext]

private theorem intNorm (w : ℚ[X]) (hw : w.natDegree = 2) :
    ∃ a b c : ℤ, ∃ k : ℚ, k ≠ 0 ∧
      C k * w = C (c:ℚ)+C (b:ℚ)*X+C (a:ℚ)*X^2 ∧
      (C c+C b*X+C a*X^2).IsPrimitive := by
  have hn : w ≠ 0 := by
    rintro rfl
    simp at hw
  obtain ⟨p, d, ⟨hp,hdeg⟩, hd, he⟩ := X13.Cover.integral_form hw.le hn
  have ep : p = C (p.coeff 0) + C (p.coeff 1)*X + C (p.coeff 2)*X^2 := by
    have h : p.natDegree < 3 := by omega
    simpa [Finset.sum_range_succ] using p.as_sum_range_C_mul_X_pow' h
  refine ⟨p.coeff 2, p.coeff 1, p.coeff 0, d⁻¹, inv_ne_zero hd, ?_, ?_⟩
  · rw [he, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
    simpa [rat] using congrArg rat ep
  · rw [← ep]
    exact hp

private theorem polyDiv (r a b c : ℤ) (ha : r ∣ a) (hb : r ∣ b) (hc : r ∣ c) :
    C r ∣ C a+C b*X+C c*X^2 := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  obtain ⟨z,rfl⟩ := hc
  exact ⟨C x+C y*X+C z*X^2, by simp only [map_mul]; ring⟩

private theorem intReverse (a b c : ℤ) (hp : (C c+C b*X+C a*X^2).IsPrimitive) :
    (C a+C b*X+C c*X^2).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro d hd
  rw [C_dvd_iff_dvd_coeff] at hd
  have ha := hd 0
  have hb := hd 1
  have hc := hd 2
  simp only [coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow] at ha hb hc
  norm_num at ha hb hc
  exact isPrimitive_iff_isUnit_of_C_dvd.mp hp d (polyDiv d c b a hc hb ha)

private theorem intTrace (w : ℚ[X]) (k : ℚ) (a b c : ℤ)
    (he : C k*w = C (c:ℚ) + C (b:ℚ)*X + C (a:ℚ)*X^2) (t : Bool) :
    rat (intU a b c t) = C k * tr t w := by
  have hs : tr t (C k*w) = C k * tr t w := by
    cases t <;> simp [tr, coeff_C_mul] <;> ring
  rw [← hs, he]
  cases t <;> simp only [tr, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] <;>
    simp [rat, intU, X23.transform] <;> ring

private theorem scaleSquare (u L M D : ℚ[X]) (k : ℚ) (hk : k ≠ 0)
    (hc : IsCoprime u L) (he : u ∣ L^2 * D - M^2) :
    IsCoprime (C k*u) L ∧ C k*u ∣ L^2 * D - M^2 := by
  have hi : C k⁻¹ * C k = 1 := by rw [← map_mul, inv_mul_cancel₀ hk, map_one]
  have hi' : IsCoprime (C k) L := ⟨C k⁻¹, 0, by rw [zero_mul, add_zero, hi]⟩
  refine ⟨hi'.mul_left hc, ?_⟩
  obtain ⟨q,hq⟩ := he
  refine ⟨C k⁻¹ * q, ?_⟩
  calc
    _ = u*q := hq
    _ = (C k⁻¹ * C k) * (u*q) := by rw [hi,one_mul]
    _ = _ := by ring

theorem integral (w V : ℚ[X]) (hw : w.natDegree = 2) (h : w ∣ F-V^2) :
    ∃ a b c : ℤ, ∃ k : ℚ, k ≠ 0 ∧
      C k * w = C (c:ℚ)+C (b:ℚ)*X+C (a:ℚ)*X^2 ∧
      (C a+C b*X+C c*X^2).IsPrimitive ∧ ¬ (2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c) ∧
      ∀ t : Bool, (intU a b c t).natDegree ≤ 2 ∧
        ∃ L M : ℚ[X], IsCoprime (rat (intU a b c t)) L ∧
          rat (intU a b c t) ∣ L^2 * rat (X23.sextic t) - M^2 := by
  obtain ⟨a,b,c,k,hk,he,hp⟩ := intNorm w hw
  have hp' := intReverse a b c hp
  refine ⟨a,b,c,k,hk,he,hp',?_,?_⟩
  · rintro ⟨ha,hb,hc⟩
    have hi := isPrimitive_iff_isUnit_of_C_dvd.mp hp' 2 (polyDiv 2 a b c ha hb hc)
    norm_num [Int.isUnit_iff] at hi
  intro t
  obtain ⟨L,M,hc,hm⟩ := shift w V hw h t
  refine ⟨intDegree _ _ _ _, L, M, ?_⟩
  rw [intTrace w k a b c he t, intSe]
  exact scaleSquare _ _ _ _ k hk hc hm

open NumberField

theorem integral_descent (w V : ℚ[X]) (hw : w.natDegree = 2) (h : w ∣ F-V^2) :
    ∃ a b c : ℤ, ∃ k : ℚ, k ≠ 0 ∧
      C k * w = C (c:ℚ)+C (b:ℚ)*X+C (a:ℚ)*X^2 ∧
      (C a+C b*X+C c*X^2).IsPrimitive ∧ ¬ (2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c) ∧
      X23.Move.Allowed ((a : 𝓞 X23.K) + b*X23.α + c*X23.α^2) ∧
      X23.Move.Allowed ((a : 𝓞 X23.K) + b*X23.β + c*X23.β^2) := by
  obtain ⟨a,b,c,k,hk,he,hp,hn,ht⟩ := integral w V hw h
  obtain ⟨hd,L,M,hc,hm⟩ := ht false
  obtain ⟨_,L',M',hc',hm'⟩ := ht true
  refine ⟨a,b,c,k,hk,he,hp,hn,?_,X23.descent_beta a b c M' L' hp hc' hm'⟩
  have ea : aeval X23.α (intU a b c false) =
      (a : 𝓞 X23.K) + b*X23.α + c*X23.α^2 := by
    change aeval X23.α (C a+C b*X+C c*X^2) = _
    simp
  rw [← ea]
  exact X23.descent false (intU a b c false) M L hp hd hc hm

end Level23
end

noncomputable section
namespace Level23
open Polynomial X23 NumberField Module

theorem cubicA : fa.natDegree = 3 := by unfold fa; compute_degree!
theorem cubicB : fb.natDegree = 3 := by unfold fb; compute_degree!

theorem coprime_ab : IsCoprime fa fb := by
  let k := C (1/92:ℚ)
  have h : k*92 = 1 := by
    unfold k
    rw [← show C (92:ℚ) = 92 by rw [map_ofNat],← map_mul]
    norm_num
  refine ⟨k*(56*X^2+11*X+91),k*(8*X^2-3*X+1),?_⟩
  unfold fa fb
  linear_combination h

def Generates (f : ℚ[X]) (x : X23.K) : Prop :=
  f.natDegree = 3 ∧ aeval x f = 0 ∧ ∃ q : ℚ[X], aeval x q = X23.z

def ix : X23.K := 1-X23.z^2
def iy : X23.K := (6*X23.z^2+5*X23.z-3)/7

theorem ix_mul : ix * X23.z = 1 := by
  unfold ix
  linear_combination -X23.z_cubic

theorem iy_mul : iy * (X23.z^2-3*X23.z+2) = 1 := by
  unfold iy
  linear_combination ((6*X23.z-13)/7) * X23.z_cubic

theorem gen_ix : Generates fa ix := by
  refine ⟨cubicA,?_,X-X^2,?_⟩
  · simp only [fa, map_add,map_sub,map_pow,aeval_X,map_one]
    unfold ix
    linear_combination (-X23.z^3 + X23.z + 1)* X23.z_cubic
  · simp only [map_sub,map_pow,aeval_X]
    unfold ix
    linear_combination -X23.z*X23.z_cubic

theorem gen_iy : Generates fb iy := by
  refine ⟨cubicB,?_,C (-42/23:ℚ)*X^2+C (25/23:ℚ)*X-C (33/23:ℚ),?_⟩
  · simp only [fb,map_add,map_sub,map_mul,map_pow,aeval_X,map_one,map_ofNat]
    unfold iy
    linear_combination ((-216*X23.z^3-540*X23.z^2-234*X23.z+271)/49)*X23.z_cubic
  · simp only [map_sub,map_add,map_pow,map_mul,aeval_C,aeval_X]
    norm_num
    unfold iy
    linear_combination ((-216*X23.z-360)/161)*X23.z_cubic

end Level23
end
noncomputable section
namespace Level23
open Polynomial X23 NumberField Module
variable {f : ℚ[X]} {x : X23.K}

theorem Generates.surj (h : Generates f x) (y : K) :
    ∃ p : ℚ[X], aeval x p = y := by
  obtain ⟨q,hq⟩ := h.2.2
  obtain ⟨p,hp⟩ := AdjoinRoot.mk_surjective (g := X23.F) y
  exact ⟨p.comp q, by rw [aeval_comp,hq,eval_mk,hp]⟩

theorem Generates.equiv (h : Generates f x) :
    ∃ e : AdjoinRoot f ≃ₐ[ℚ] K, ∀ p : ℚ[X], e (AdjoinRoot.mk f p) = aeval x p := by
  have fn : f ≠ 0 := fun e => by have := h.1; simp [e] at this
  let _ : Module.Finite ℚ (AdjoinRoot f) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux fn)
  let m := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ K) x (by
    rw [Algebra.toRingHom_ofId,← aeval_def]; exact h.2.1)
  have me (p) : m (AdjoinRoot.mk f p) = aeval x p := by
    unfold m
    rw [AdjoinRoot.liftAlgHom_mk,Algebra.toRingHom_ofId,← aeval_def]
  have hs : Function.Surjective m := by
    intro y
    obtain ⟨p,hp⟩ := h.surj y
    exact ⟨AdjoinRoot.mk f p,(me p).trans hp⟩
  have hi : Function.Injective m := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := m.toLinearMap) ?_).mpr hs
    rw [(AdjoinRoot.powerBasis fn).finrank,AdjoinRoot.powerBasis_dim,h.1,X23.degree]
  exact ⟨AlgEquiv.ofBijective m ⟨hi,hs⟩,me⟩

theorem Generates.dvd (h : Generates f x) (p : ℚ[X]) :
    f ∣ p ↔ aeval x p = 0 := by
  obtain ⟨e,he⟩ := h.equiv
  rw [←he,← AdjoinRoot.mk_eq_zero,map_eq_zero_iff e e.injective]

theorem Generates.prime (h : Generates f x) : Prime f := by
  refine ⟨fun e => by have := h.1; simp [e] at this,
    not_isUnit_of_natDegree_pos _ (by rw [h.1]; decide),?_⟩
  intro a b hd
  rw [h.dvd,map_mul,mul_eq_zero] at hd
  rwa [h.dvd,h.dvd]

theorem Generates.norm (h : Generates f x) (p : ℚ[X]) :
    Algebra.norm ℚ (aeval x p) = N f p := by
  have fn : f ≠ 0 := fun e => by have := h.1; simp [e] at this
  have fi := inv_ne_zero (leadingCoeff_ne_zero.mpr fn)
  have hm : (C f.leadingCoeff⁻¹ * f).Monic := by
    rw [mul_comm]; exact monic_mul_leadingCoeff_inv fn
  have hh : Generates (C f.leadingCoeff⁻¹ * f) x :=
    ⟨by rw [natDegree_C_mul fi,h.1],by rw [map_mul,h.2.1,mul_zero],h.2.2⟩
  obtain ⟨e,he⟩ := hh.equiv
  rw [←he,Algebra.norm_eq_of_algEquiv,AdjoinRoot.norm_mk_eq_resultant hm,
    natDegree_C_mul fi,resultant_C_mul_left,N,inv_pow,div_eq_mul_inv,mul_comm]

theorem sf_F : Squarefree F :=
  squarefree_mul_iff.mpr ⟨coprime_ab.isRelPrime,gen_ix.prime.irreducible.squarefree,
    gen_iy.prime.irreducible.squarefree⟩

set_option maxHeartbeats 500000 in
theorem coprime_F {w : ℚ[X]} (hw : w.natDegree = 2) : IsCoprime F w := by
  have hn : w ≠ 0 := fun e => by simp [e] at hw
  have he {f : ℚ[X]} {x : X23.K} (h : Generates f x) : IsCoprime f w := by
    apply h.prime.irreducible.coprime_iff_not_dvd.mpr
    intro hd
    have := natDegree_le_of_dvd hd hn
    rw [h.1,hw] at this
    omega
  exact (he gen_ix).mul_left (he gen_iy)
end Level23
end

noncomputable section
namespace Level23
open Polynomial X23 NumberField
open scoped nonZeroDivisors
variable {W V f : ℚ[X]} {x : K} {ξ : 𝓞 K} {a b c : ℤ} {k : ℚ}

theorem deg_F6 : F.natDegree = 6 := by
  change (fa*fb).natDegree = 6
  rw [natDegree_mul gen_ix.prime.ne_zero gen_iy.prime.ne_zero,cubicA,cubicB]

theorem n_square_pair (hw : W.natDegree = 2) (he : W ∣ F-V^2) :
    N fa W * N fb W ≠ 0 ∧ IsSquare (N fa W * N fb W) := by
  rw [←n_product gen_ix.prime.ne_zero gen_iy.prime.ne_zero]
  change N F W ≠ 0 ∧ IsSquare (N F W)
  have wn : W ≠ 0 := fun e => by simp [e] at hw
  have fn : F ≠ 0 := fun e => by simpa [e] using deg_F6
  refine ⟨div_ne_zero (resultant_ne_zero _ _ (coprime_F hw))
    (pow_ne_zero _ (leadingCoeff_ne_zero.mpr fn)),W.leadingCoeff^3*N W V/F.leadingCoeff,?_⟩
  have h := n_pad (f := W) (g := F) wn le_rfl
  rw [n_eq wn he,n_square wn] at h
  unfold N at h ⊢
  rw [resultant_comm,h,hw,deg_F6]
  ring

def liftK (a : 𝓞 K) : K := algebraMap (𝓞 K) K a

theorem beta_inv : iy * liftK β = 1 := by
  unfold liftK β
  rw [map_add,map_sub,map_mul,map_pow,map_ofNat,map_ofNat]
  exact iy_mul

theorem lift_coord (hx : x * liftK ξ = 1)
    (hw : C k*W = C (c:ℚ)+C (b:ℚ)*X+C (a:ℚ)*X^2) :
    liftK ((a : 𝓞 K)+b*ξ+c*ξ^2) = liftK ξ ^ 2 * (algebraMap ℚ K k * aeval x W) := by
  have he := congrArg (aeval x) hw
  simp only [map_mul,map_add,map_pow,aeval_C,aeval_X,map_intCast] at he
  rw [he]
  have h : liftK ((a : 𝓞 K)+b*ξ+c*ξ^2) = (a:K)+b*liftK ξ+c*liftK ξ^2 := by
    simp only [liftK,map_add,map_mul,map_intCast,map_pow]
  rw [h]
  linear_combination -((b:K)*liftK ξ+a*(x*liftK ξ+1))*hx

theorem lift_norm (hf : Generates f x) (hx : x * liftK ξ = 1)
    (hw : C k*W = C (c:ℚ)+C (b:ℚ)*X+C (a:ℚ)*X^2) :
    (Algebra.norm ℤ ((a : 𝓞 K)+b*ξ+c*ξ^2) : ℚ) =
    Algebra.norm ℚ (liftK ξ) ^ 2 * (k^3 * N f W) := by
  rw [← show algebraMap ℤ ℚ (Algebra.norm ℤ ((a : 𝓞 K)+b*ξ+c*ξ^2)) =
    (Algebra.norm ℤ ((a : 𝓞 K)+b*ξ+c*ξ^2) : ℚ) from rfl,
    ← Algebra.norm_localization (Sₘ := K) ℤ (nonZeroDivisors ℤ)]
  change Algebra.norm ℚ (liftK _) = _
  rw [lift_coord hx hw,map_mul,map_pow,map_mul,hf.norm,Algebra.norm_algebraMap,X23.degree]


theorem norm_both (hw : W.natDegree = 2) (he : W ∣ F-V^2) (hk : k ≠ 0)
    (hp : C k*W = C (c:ℚ)+C (b:ℚ)*X+C (a:ℚ)*X^2) :
    (Algebra.norm ℤ ((a:𝓞 K)+b*α+c*α^2) : ℚ) *
          (Algebra.norm ℤ ((a:𝓞 K)+b*β+c*β^2) : ℚ) ≠ 0 ∧
    IsSquare ((Algebra.norm ℤ ((a:𝓞 K)+b*α+c*α^2) : ℚ) *
          (Algebra.norm ℤ ((a:𝓞 K)+b*β+c*β^2) : ℚ)) := by
  have hx : ix * liftK α = 1 := ix_mul
  have nx : Algebra.norm ℚ (liftK α) ≠ 0 := by
    have h := congrArg (Algebra.norm ℚ) hx
    rw [map_mul,map_one] at h
    exact right_ne_zero_of_mul (ne_zero_of_eq_one h)
  have ny : Algebra.norm ℚ (liftK β) ≠ 0 := by
    have h := congrArg (Algebra.norm ℚ) beta_inv
    rw [map_mul,map_one] at h
    exact right_ne_zero_of_mul (ne_zero_of_eq_one h)
  rw [lift_norm gen_ix hx hp,lift_norm gen_iy beta_inv hp]
  obtain ⟨hn,t,ht⟩ := n_square_pair hw he
  constructor
  · have ha := left_ne_zero_of_mul hn
    have hb := right_ne_zero_of_mul hn
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ nx) (mul_ne_zero (pow_ne_zero _ hk) ha))
      (mul_ne_zero (pow_ne_zero _ ny) (mul_ne_zero (pow_ne_zero _ hk) hb))
  · refine ⟨Algebra.norm ℚ (liftK α)*Algebra.norm ℚ (liftK β)*k^3*t,?_⟩
    linear_combination (Algebra.norm ℚ (liftK α)*Algebra.norm ℚ (liftK β)*k^3)^2 * ht

theorem root_mod (hf : Generates f x) (hx : x * liftK ξ = 1)
    (hp : C k*W = C (c:ℚ)+C (b:ℚ)*X+C (a:ℚ)*X^2)
    (d : ℤ) (hs : IsSquare ((d:𝓞 K)*((a:𝓞 K)+b*ξ+c*ξ^2))) :
    ∃ p : ℚ[X], f ∣ p^2-C ((d:ℚ)*k)*W := by
  obtain ⟨t,ht⟩ := hs
  obtain ⟨p,hp'⟩ := hf.surj (x * liftK t)
  refine ⟨p,?_⟩
  rw [hf.dvd,map_sub,map_pow,hp',map_mul,aeval_C,map_mul,map_intCast]
  have hv := congrArg (algebraMap (𝓞 K) K) ht
  rw [map_mul,map_mul,map_intCast] at hv
  change (d : K)*liftK _ = liftK t * liftK t at hv
  rw [lift_coord hx hp] at hv
  rw [mul_pow,sq (liftK t),←hv]
  linear_combination ((d:K)*algebraMap ℚ K k*aeval x W*(x*liftK ξ+1))*hx

end Level23
end

noncomputable section
namespace Level23
open Polynomial
theorem quad_deg (r δ : ℚ) : (U r δ).natDegree = 2 := by
  unfold U
  rw [natDegree_sub_C,natDegree_pow,natDegree_X_sub_C]

theorem quad_monic (r δ : ℚ) : (U r δ).Monic := by
  unfold U
  have h := (monic_X_sub_C r).pow 2
  rw [Monic,leadingCoeff_sub_of_degree_lt (degree_lt_degree
    (by rw [natDegree_C,natDegree_pow,natDegree_X_sub_C]; decide)),h.leadingCoeff]

theorem quad_sf (r δ : ℚ) (hd : δ ≠ 0) : Squarefree (U r δ) := by
  apply Polynomial.Separable.squarefree
  rw [separable_def]
  have he : C δ⁻¹*C δ = 1 := by rw [←map_mul,inv_mul_cancel₀ hd,map_one]
  have hh : C ((2:ℚ)⁻¹)*2 = 1 := by
    rw [← show C (2:ℚ) = 2 by rw [map_ofNat],←map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  refine ⟨-C δ⁻¹,C ((2:ℚ)⁻¹)*C δ⁻¹*(X-C r),?_⟩
  have der : derivative (U r δ) = 2*(X-C r) := by
    simp only [U,derivative_sub,derivative_pow,derivative_C,derivative_X,
      mul_one,sub_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one,map_ofNat]
  rw [der,U]
  linear_combination he + C δ⁻¹*(X-C r)^2*hh

theorem half_special (r δ A B d : ℚ) (s : ℚ[X])
    (hδ : δ ≠ 0) (hd : d ≠ 0) (hs : F ∣ s^2-C d*U r δ) (hg : U r δ ∣ (R r A B)^2-F) :
    ∃ (l w : ℚ[X]) (t : ℚ), l.natDegree ≤ 3 ∧ w.natDegree ≤ 2 ∧ Prim w ∧
      t ≠ 0 ∧ l^2-C d*U r δ*w^2 = C (t^2)*F ∧ U r δ ∣ l-C t*R r A B := by
  have hc : IsCoprime (U r δ) (R r A B) := by
    obtain ⟨v,w,he⟩ := (coprime_F (quad_deg r δ)).symm
    obtain ⟨q,hq⟩ := hg
    refine ⟨v-w*q,w*R r A B,?_⟩
    linear_combination he + w*hq
  exact halving cubicA cubicB coprime_ab sf_F (quad_deg r δ) (quad_monic r δ)
    (quad_sf r δ hδ) hc hd hs hg
end Level23
end

noncomputable section
namespace Level23
open Polynomial

theorem all_squares (W V : ℚ[X]) (hw : W.natDegree = 2) (hv : W ∣ F-V^2) :
    ∃ (d : ℚ) (s : ℚ[X]), (E d 0 ∨ E d 1) ∧ F ∣ s^2-C d*W := by
  obtain ⟨a,b,c,k,hk,hp,_,hn,ha,hb⟩ := integral_descent W V hw hv
  obtain ⟨hnm,hsm⟩ := norm_both hw hv hk hp
  obtain ⟨d,hd,hs,ht⟩ := X23.common_squares a b c hn ha hb hnm hsm
  have hx : ix * liftK X23.α = 1 := ix_mul
  obtain ⟨p,hp'⟩ := root_mod gen_ix hx hp d hs
  obtain ⟨q,hq⟩ := root_mod gen_iy beta_inv hp d ht
  obtain ⟨s,he⟩ := join_roots coprime_ab hp' hq
  exact change_d (mul_ne_zero (Int.cast_ne_zero.mpr hd) hk) he

end Level23
end
