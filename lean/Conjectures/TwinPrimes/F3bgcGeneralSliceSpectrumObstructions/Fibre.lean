import Conjectures.TwinPrimes.F3bgcGeneralSliceSpectrumObstructions.Burgess
-- SPDX-License-Identifier: Apache-2.0

section
/-
SPDX-License-Identifier: Apache-2.0
Factoring off all small primes, and packing smooth moduli into layers.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s t i : ℕ} {x y p q Q : R}

def Rough (t : ℕ) (x : R) := ∀ p : R, Irreducible p → p ∣ x → t ≤ p.natDegree

theorem Rough.mul (hx : Rough t x) (hy : Rough t y) : Rough t (x*y) :=
  fun p hi hp => (hi.prime.dvd_or_dvd hp).elim (hx p hi) (hy p hi)

theorem Rough.dvd (h : Rough t y) (hd : x ∣ y) : Rough t x :=
  fun _ hi hp => h _ hi (hp.trans hd)

theorem coprime_test (hx : x ≠ 0) (h : ∀ p : R, Irreducible p → p ∣ x → p ∣ y → False) :
    IsCoprime x y := by
  refine IsRelPrime.isCoprime ?_
  intro a ha hb
  by_contra hn
  obtain ⟨p,hi,hp⟩ := WfDvdMonoid.exists_irreducible_factor hn (ne_zero_of_dvd_ne_zero hx ha)
  exact h p hi (hp.trans ha) (hp.trans hb)

theorem square_test (hx : x ≠ 0) (h : ∀ p : R, Irreducible p → p^2 ∣ x → False) :
    Squarefree x := by
  intro a ha
  by_contra hn
  obtain ⟨p,hi,hp⟩ := WfDvdMonoid.exists_irreducible_factor hn
    (ne_zero_of_dvd_ne_zero hx ((dvd_mul_left _ _).trans ha))
  exact h p hi (by rw [pow_two]; exact (mul_dvd_mul hp hp).trans ha)

theorem Rough.cop (hr : Rough t Q) (hq : Q ≠ 0) (hs : Smooth t x) :
    IsCoprime Q x :=
  coprime_test hq (fun _ hi h₁ h₂ => (hs _ hi h₂).not_ge (hr _ hi h₁))

theorem irred_smooth (hp : Irreducible p) (ht : p.natDegree < t) : Smooth t p :=
  smooth_small hp.ne_zero ht

theorem irred_rough (hp : Irreducible p) (ht : t ≤ p.natDegree) : Rough t p :=
  fun _ hi h => ht.trans (natDegree_le_of_dvd (hi.dvd_symm hp h) hi.ne_zero)

theorem unit_smooth (ht : 0 < t) : Smooth t 1 := smooth_small one_ne_zero (by simpa)

theorem maximal_part (hx : x ≠ 0) (P : R → Prop) (h : P 1) :
    ∃ a c : R, x = a*c ∧ a.Monic ∧ P a ∧
      ∀ p : R, Irreducible p → p ∣ c → ¬ P (a*nm p) := by
  have h₁ : (1:R) ∈ (divs x).filter P :=
    mem_filter.mpr ⟨(div_mem hx).mpr ⟨monic_one,one_dvd _⟩,h⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image _ natDegree ⟨_,h₁⟩
  obtain ⟨hd,hp⟩ := mem_filter.mp ha
  obtain ⟨hm,c,hc⟩ := (div_mem hx).mp hd
  refine ⟨a,c,hc,hm,hp,fun p hi he hl => ?_⟩
  have hh : a*nm p ∣ x := hc.symm ▸ mul_dvd_mul dvd_rfl ((nm_dvd hi.ne_zero).trans he)
  have ht := hmax _ (mem_filter.mpr ⟨(div_mem hx).mpr
    ⟨hm.mul (nm_monic hi.ne_zero),hh⟩,hl⟩)
  rw [natDegree_mul hm.ne_zero (nm_monic hi.ne_zero).ne_zero,nm_natDegree hi.ne_zero] at ht
  have := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
  omega

theorem rough_part (hx : x ≠ 0) (ht : 0 < t) :
    ∃ q y : R, x = q*y ∧ q.Monic ∧ Rough t q ∧ Smooth t y := by
  obtain ⟨a,c,hc,hm,hp,he⟩ := maximal_part hx (Smooth t) (unit_smooth ht)
  have hn : c ≠ 0 := right_ne_zero_of_mul (hc ▸ hx)
  have hr : Rough t c := by
    intro p hi h
    by_contra! hl
    exact he _ hi h (hp.mul ((irred_smooth hi hl).dvd (nm_dvd hi.ne_zero)))
  refine ⟨nm c,a*C c.leadingCoeff,?_,nm_monic hn,hr.dvd (nm_dvd hn),
    hp.mul (smooth_small (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn))
      (by rw [natDegree_C]; exact ht))⟩
  exact hc.trans ((congrArg (fun y => a*y) (eq_C_nm hn)).trans (by ring))

theorem chunk (hx : x ≠ 0) (hs : Smooth (40000*s) x) (hh : 80000*s < x.natDegree) :
    ∃ q y : R, x = q*y ∧ 40000*s < q.natDegree ∧ q.natDegree ≤ 80000*s := by
  obtain ⟨a,c,hc,hm,hp,he⟩ := maximal_part hx (fun a => a.natDegree ≤ 80000*s)
    (by simp)
  refine ⟨a,c,hc,?_,hp⟩
  have hn : c ≠ 0 := right_ne_zero_of_mul (hc ▸ hx)
  rw [hc,natDegree_mul hm.ne_zero hn] at hh
  obtain ⟨p,hi,hd⟩ := exists_irreducible_of_natDegree_pos (show 0 < c.natDegree by omega)
  have ht := hs p hi (hd.trans (by rw [hc]; exact dvd_mul_left _ _))
  have hu := he p hi hd
  rw [natDegree_mul hm.ne_zero (nm_monic hi.ne_zero).ne_zero,nm_natDegree hi.ne_zero] at hu
  omega


structure LocalFactors (f : R → R → ℝ) : Prop where
  period : ∀ q, q ≠ 0 → Period q (f q)
  mul : ∀ q y, q ≠ 0 → y ≠ 0 → f (q*y) = fun x => f q x * f y x

theorem pack_local {x : R} {f : R → R → ℝ} (hf : LocalFactors f) (hx : x ≠ 0)
    (hs : Smooth (40000*s) x) (hc : IsCoprime Q x) :
    ∃ L : List R, Layers L (f x) ∧ Ready s Q L ∧
      40000*s*L.length ≤ x.natDegree+40000*s := by
  by_cases hl : x.natDegree ≤ 80000*s
  · refine ⟨[x],(hf.period _ hx).layers,?_,by simp⟩
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact ⟨hl,hc⟩
  obtain ⟨q,y,heq,h₁,h₂⟩ := chunk hx hs (lt_of_not_ge hl)
  rw [heq] at hx hs hc ⊢
  obtain ⟨hn,hy⟩ := mul_ne_zero_iff.mp hx
  obtain ⟨hq,hc'⟩ := IsCoprime.mul_right_iff.mp hc
  obtain ⟨L,hf',hr,he⟩ := pack_local hf hy (hs.dvd (dvd_mul_left ..)) hc'
  rw [hf.mul _ _ hn hy]
  refine ⟨q::L,⟨_,_,hf.period _ hn,hf',fun _ => rfl⟩,?_,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|h
    · exact ⟨h₂,hq⟩
    exact hr _ h
  rw [List.length_cons,Nat.mul_succ,natDegree_mul hn hy]
  omega
termination_by x.natDegree
decreasing_by
  rw [heq,natDegree_mul hn hy]
  omega

def permitted (x y : R) : ℝ := if IsCoprime x y then 1 else 0

theorem permitted_le (x y : R) : |permitted x y| ≤ 1 := by
  unfold permitted
  split <;> simp

theorem permitted_mul (x y z : R) : permitted x (y*z) = permitted x y * permitted x z := by
  simp only [permitted,IsCoprime.mul_right_iff]
  split_ifs <;> simp_all

theorem permitted_mod {z : R} (h : z ∣ x-y) : permitted x z = permitted y z := by
  have he : IsCoprime x z ↔ IsCoprime y z :=
    ⟨fun hh => cop_shift hh (by rw [← neg_sub]; exact dvd_neg.mpr h), fun hh => cop_shift hh h⟩
  simp only [permitted,he]

def respects (g : R → R) := ∀ p x y : R, p ∣ x-y → p ∣ g x-g y

theorem respects_aff (u a : R) : respects (fun x => u+a*x) := by
  intro p x y h
  rw [add_sub_add_left_eq_sub,← mul_sub]
  exact dvd_mul_of_dvd_right h _

theorem respects_cube (u a : R) : respects (fun x => u+a*x^3) := by
  intro p x y h
  rw [add_sub_add_left_eq_sub,← mul_sub,← sub_pow_char]
  exact dvd_mul_of_dvd_right (dvd_pow h (by decide : 3 ≠ 0)) _

theorem permitted_factors {f : R → R} (hf : respects f) :
    LocalFactors (fun q x => permitted (f x) q) :=
  ⟨fun q _ => ⟨fun _ => permitted_le _ _,fun _ _ h => permitted_mod (hf q _ _ h)⟩,
    fun _ _ _ _ => funext (fun _ => permitted_mul ..)⟩

theorem symbol_factors {f : R → R} (hf : respects f) :
    LocalFactors (fun q x => (Jc (f x) q : ℝ)) := by
  refine ⟨fun q hq => ⟨fun _ => Jc_small _ _,fun _ _ h =>
    congrArg Int.cast (jc_mod hq (hf q _ _ h))⟩,?_⟩
  intro q y hq hy
  funext z
  simp only [J_mul_right hq hy,Int.cast_mul]

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Combining shifted quadratic symbols and accumulating the degrees of
the auxiliary factors.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s H B D : ℕ} {Q p q y a u : R} {F G : R → ℝ}

def Modular (B s : ℕ) (Q : R) (F : R → ℝ) :=
  ∃ L : List R, Layers L F ∧ Ready s Q L ∧ 40000*s*L.length ≤ B

def Twisted (B s H : ℕ) (Q p : R) (F : R → ℝ) :=
  ∃ (A : R → ℝ) (t : R), Modular B s Q A ∧ ∀ x ∈ V H, F x = A x * (Jc (x+t) p : ℝ)

theorem Modular.mul (h : Modular B s Q F) (h' : Modular D s Q G) :
    Modular (B+D) s Q (fun x => F x * G x) := by
  obtain ⟨L,hl,hr,he⟩ := h
  obtain ⟨U,hu,hr',he'⟩ := h'
  exact ⟨_,hl.join hu,ready_join hr hr',by rw [List.length_append,mul_add]; omega⟩

theorem Modular.scale (h : Modular B s Q F) {c : ℝ} (hc : |c| ≤ 1) :
    Modular B s Q (fun x => c*F x) := by
  obtain ⟨L,hl,hr,he⟩ := h
  exact ⟨L,hl.scale hc,hr,he⟩

theorem Twisted.congr (h : Twisted B s H Q p F)
    (he : ∀ x ∈ V H, G x = F x) : Twisted B s H Q p G := by
  obtain ⟨A,t,ha,ht⟩ := h
  exact ⟨A,t,ha,fun _ hx => (he _ hx).trans (ht _ hx)⟩

theorem Twisted.scale (h : Twisted B s H Q p F) {c : ℝ} (hc : |c| ≤ 1) :
    Twisted B s H Q p (fun x => c*F x) := by
  obtain ⟨A,t,ha,ht⟩ := h
  exact ⟨_,t,ha.scale hc,fun x hx => by dsimp only; rw [ht x hx,mul_assoc]⟩

theorem Twisted.extra (h : Twisted B s H Q p F) (h' : Modular D s Q G) :
    Twisted (B+D) s H Q p (fun x => F x * G x) := by
  obtain ⟨A,t,ha,ht⟩ := h
  exact ⟨_,t,ha.mul h',fun x hx => by dsimp only; rw [ht x hx]; ring⟩

theorem Twisted.combine (h : Twisted B s H Q p F) (h' : Twisted D s H Q q G)
    (hp : p ≠ 0) (hq : q ≠ 0) (hc : IsCoprime p q) :
    Twisted (B+D) s H Q (p*q) (fun x => F x * G x) := by
  obtain ⟨A,u,ha,hu⟩ := h
  obtain ⟨Y,v,hy,hv⟩ := h'
  obtain ⟨t,h₁,h₂⟩ := crt hc u v
  refine ⟨_,t,ha.mul hy,fun x hx => ?_⟩
  have he₁ : p ∣ x+t-(x+u) := by rwa [add_sub_add_left_eq_sub]
  have he₂ : q ∣ x+t-(x+v) := by rwa [add_sub_add_left_eq_sub]
  dsimp only
  rw [hu x hx,hv x hx,J_mul_right hp hq,jc_mod hp he₁,jc_mod hq he₂,Int.cast_mul]
  ring

theorem Twisted.bound (a : Funds n k b s) (t : Target n s Q)
    (h₁ : 30000*s ≤ Q.natDegree) (h₂ : Q.natDegree+600000*s ≤ 4*H)
    (h₃ : 1000000*s ≤ H) (h₄ : H ≤ n) (hf : Twisted B s H Q Q F) (hb : B ≤ 100*n) :
    3^(10000*(b*k))*|∑ x ∈ V H, F x| ≤ (3:ℝ)^H := by
  obtain ⟨f,t₀,⟨L,hl,hr,he⟩,ht⟩ := hf
  have hc : L.length ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ a.pos
    rw [mul_assoc,mul_comm s L.length] at he
    have := a.bounded
    omega
  rw [sum_congr rfl ht]
  exact burgess a t h₁ h₂ h₃ h₄ hc hr hl t₀

theorem LocalFactors.modular {f : R → R → ℝ} (hf : LocalFactors f) (hy : y ≠ 0)
    (hs : Smooth (40000*s) y) (hc : IsCoprime Q y) (hh : y.natDegree+40000*s ≤ B) :
    Modular B s Q (f y) := by
  obtain ⟨L,hl,hr,he⟩ := pack_local hf hy hs hc
  exact ⟨L,hl,hr,he.trans hh⟩

theorem affine_symbol (hp : p ≠ 0) (hy : y ≠ 0) (hc : IsCoprime p a)
    (hs : Smooth (40000*s) y) (hq : IsCoprime Q y) (hh : y.natDegree+40000*s ≤ B)
    (hm : p.Monic) (u : R) :
    Twisted B s H Q p (fun x => (Jc (u+a*x) (p*y) : ℝ)) := by
  obtain ⟨t,_,ht⟩ := residue_inverse hm hc u
  have h := (symbol_factors (respects_aff u a)).modular hy hs hq hh
  refine ⟨_,t,h.scale (Jc_small a p),fun x _ => ?_⟩
  have he : p ∣ u+a*x-a*(x+t) := by
    rw [show u+a*x-a*(x+t) = u-a*t by ring]
    exact ht
  dsimp only
  rw [J_mul_right hp hy,jc_mod hp he,J_mul_left hp,Int.cast_mul,Int.cast_mul]
  ring

theorem cubic_symbol (hp : p.Monic) (hf : Squarefree p) (hy : y ≠ 0) (hc : IsCoprime p a)
    (hs : Smooth (40000*s) y) (hq : IsCoprime Q y) (hh : y.natDegree+40000*s ≤ B)
    (u : R) :
    Twisted B s H Q p (fun x => (Jc (u+a*x^3) (p*y) : ℝ)) := by
  obtain ⟨t,ht⟩ := cube_shift hp hf hc u
  have h := (symbol_factors (respects_cube u a)).modular hy hs hq hh
  refine ⟨_,t,h.scale (Jc_small a p),fun x _ => ?_⟩
  dsimp only
  rw [J_mul_right hp.ne_zero hy,translated_symb hp.ne_zero ht,Int.cast_mul,Int.cast_mul]
  ring

theorem masked_mu (ha : a.Monic) (hy : y.Monic) :
    mu (a*y) = mu a * mu y * permitted y a := by
  by_cases hc : IsCoprime y a
  · rw [permitted,ite_eq_left hc,mu_cop ha hy hc.symm,mul_one]
  have hs : ¬ Squarefree (a*y) := fun h => hc (squarefree_mul_iff.mp h).1.isCoprime.symm
  rw [permitted,ite_eq_right hc,mu_sf (a*y),ite_eq_right hs,mul_zero]

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Discarding a coprimality mask at large prime factors. Each such
prime detects at most one residue class.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s H i : ℕ} {F N v p x y : R} {U : Finset R}

theorem prime_hits (a : Scales n k b s) (hv : v ≠ 0) (hh : v.natDegree ≤ 20*n)
    (hu : U ⊆ V H) (hl : 30000*s ≤ H)
    (P : R → Prop) (f : R → R)
    (hw : ∀ z ∈ U, ∃ p : R, p ∣ v ∧ 30000*s ≤ p.natDegree ∧ P p ∧ p ∣ f z)
    (hr : ∀ p, p ∣ v → 30000*s ≤ p.natDegree → P p → ∀ x y, p ∣ f x → p ∣ f y → p ∣ x-y) :
    U.card ≤ 3^(H-20000*s) := by
  have hk := a.sk
  refine cover (j := H-30000*s)
    (fun z (q : R) => 30000*s ≤ q.natDegree ∧ ∃ p : R, p ∣ v ∧ nm p = q ∧
      30000*s ≤ p.natDegree ∧ P p ∧ p ∣ f z) (a.small.div v hv hh) ?_ ?_ (by omega)
  · intro z hz
    obtain ⟨p,hp,hd,ht⟩ := hw z hz
    have hn := ne_zero_of_dvd_ne_zero hv hp
    exact ⟨nm p,(div_mem hv).mpr ⟨nm_monic hn,(nm_dvd hn).trans hp⟩,
      hd.trans (nm_natDegree hn).ge,p,hp,rfl,hd,ht⟩
  intro q hq T hT
  rcases T.eq_empty_or_nonempty with he|⟨w,hw⟩
  · simp [he]
  have hq' := (hT _ hw).2.1
  refine (count_class (d := q) (H := H) (fun _ h => hu (hT _ h).1) ?_).trans
    (nPow (by omega))
  intro x hx y hy
  obtain ⟨p,hp,rfl,hd,hx'⟩ := (hT x hx).2.2
  obtain ⟨p',hp',he,hd',hy'⟩ := (hT y hy).2.2
  have hn := nm_dvd (ne_zero_of_dvd_ne_zero hv hp)
  have hn' := nm_dvd (ne_zero_of_dvd_ne_zero hv hp')
  have h₁ : p ∣ p' := (dvd_nm p).trans (he ▸ hn')
  exact hn.trans (hr _ hp hd hx'.1 x y hx'.2 (h₁.trans hy'.2))

theorem mask_hits (a : Scales n k b s) (hv : v ≠ 0) (hh : v.natDegree ≤ 20*n)
    (hr : Rough (40000*s) v) (hl : 30000*s ≤ H) (hc : IsCoprime N F) :
    ((V H).filter (fun x => ¬ IsCoprime (F+N*x^3) v)).card ≤ 3^(H-20000*s) := by
  refine prime_hits a hv hh (filter_subset _ _) hl Irreducible (fun x => F+N*x^3) ?_ ?_
  · intro z hz
    have hn := (mem_filter.mp hz).2
    by_contra! h
    refine hn (coprime_test hv (fun p hi hp hf => ?_)).symm
    exact h p hp ((by omega : 30000*s ≤ 40000*s).trans (hr _ hi hp)) hi hf
  intro p _ _ hi x y hx hy
  have h := dvd_sub hx hy
  rw [add_sub_add_left_eq_sub,← mul_sub,← sub_pow_char] at h
  rcases hi.prime.dvd_or_dvd h with hn|hd
  · have hF := (dvd_add_left (dvd_mul_of_dvd_left hn _)).mp hx
    exact (hi.not_isUnit (hc.isRelPrime hn hF)).elim
  exact hi.prime.dvd_of_dvd_pow hd

theorem restore {f : R → ℝ} (P : R → Prop) [DecidablePred P]
    (hf : ∀ x ∈ V H, |f x| ≤ 1)
    (h₁ : 3^(i+1)*|∑ x ∈ V H, f x| ≤ (3:ℝ)^H)
    (h₂ : ((V H).filter (fun x => ¬P x)).card ≤ 3^(H-(i+1))) (hi : i+1 ≤ H) :
    3^i*|∑ x ∈ V H, f x * (if P x then 1 else 0)| ≤ (3:ℝ)^H := by
  have he (x : R) : f x * (if P x then 1 else 0) = if P x then f x else 0 := by
    split <;> simp
  simp only [he,← sum_filter]
  have hh := abs_sum_card _ f (fun _ h => hf _ (mem_filter.mp h).1 :
    ∀ x ∈ (V H).filter (fun x => ¬P x), |f x| ≤ 1)
  have h₃ : 3^(i+1)*|∑ x ∈ (V H).filter (fun x => ¬P x), f x| ≤ (3:ℝ)^H := by
    refine (mul_le_mul_of_nonneg_left (hh.trans (real_pow h₂)) (by positivity)).trans ?_
    rw [← pow_add,Nat.add_sub_of_le hi]
  rw [eq_sub_of_add_eq (sum_filter_add_sum_filter_not (V H) P f)]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans ?_
  rw [pow_succ] at h₁ h₃
  linarith only [h₁,h₃,show (0:ℝ) ≤ 3^H by positivity]

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
The Wronskian after removing the common factor of a cubic orbit.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s H : ℕ} {P L N F a W Q q p y : R} {B : R → ℝ}

structure Remove (P L a F N : R) : Prop where
  mon : a.Monic
  base : P = a*F
  step : L = a*N
  cop : IsCoprime N F

theorem remove (hp : P.Monic) (L : R) :
    Remove P L (overlap P L) (P/overlap P L) (L/overlap P L) := by
  have hm := overlap_monic hp L
  refine ⟨hm,(EuclideanDomain.mul_div_cancel' hm.ne_zero (gcd_dvd_left _ _)).symm,
    (EuclideanDomain.mul_div_cancel' hm.ne_zero (gcd_dvd_right _ _)).symm,?_⟩
  exact (isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hm.ne_zero).symm

theorem Remove.wr (r : Remove P L a F N) :
    FlatThree.wr L P = a^2*FlatThree.wr N F := by rw [r.base,r.step,wr_common]

theorem Remove.ident (r : Remove P L a F N) (x : R) :
    P+L*x^3 = a*(F+N*x^3) := by rw [r.base,r.step]; ring

theorem Remove.members (r : Remove P L a F N) {x : R} (h : P+L*x^3 ∈ M n) :
    F+N*x^3 ∈ M (n-a.natDegree) := by
  rw [r.ident] at h
  obtain ⟨hm,ht⟩ := mMem.mp h
  rw [natDegree_mul r.mon.ne_zero (right_ne_zero_of_mul hm.ne_zero)] at ht
  exact mMem.mpr ⟨r.mon.of_mul_monic_left hm,by omega⟩

theorem Remove.ne (r : Remove P L a F N) (hl : L ≠ 0) : N ≠ 0 :=
  right_ne_zero_of_mul (r.step ▸ hl)

theorem Remove.mu (r : Remove P L a F N) {x : R} (h : P+L*x^3 ∈ M n) :
    FlatThree.mu (P+L*x^3) =
      FlatThree.mu a * FlatThree.mu (F+N*x^3) * permitted (F+N*x^3) a := by
  rw [r.ident,masked_mu r.mon (mMem.mp (r.members h)).1]

def SimpleLarge (s : ℕ) (L W : R) :=
  ∀ p : R, Irreducible p → 40000*s ≤ p.natDegree → p ∣ W → (¬p ∣ L) ∧ (¬p^2 ∣ W)

theorem SimpleLarge.cut (h : SimpleLarge s L W) (hw : W ≠ 0) (hs : 0 < s) :
    ∃ q y : R, W = q*y ∧ q.Monic ∧ Rough (40000*s) q ∧ Squarefree q ∧
      IsCoprime q L ∧ Smooth (40000*s) y := by
  obtain ⟨q,y,he,hm,hr,hy⟩ := rough_part hw (by omega : 0 < 40000*s)
  have hq : q ∣ W := ⟨_,he⟩
  refine ⟨q,y,he,hm,hr,square_test hm.ne_zero ?_,coprime_test hm.ne_zero ?_,hy⟩
  · intro p hi hp
    have ht : p ∣ q := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hp
    exact (h _ hi (hr _ hi ht) (ht.trans hq)).2 (hp.trans hq)
  · exact fun _ hi hp => (h _ hi (hr _ hi hp) (hp.trans hq)).1

theorem symbol_mu (r : Remove P L a F N) (hl : L ≠ 0)
    (hm : ∀ x ∈ V H, P+L*x^3 ∈ M n) (hw : wr N F ≠ 0) (he : wr N F = q*y)
    (hq : q.Monic) (hsq : Squarefree q) (hc : IsCoprime q L)
    (hs : Smooth (40000*s) y) (hQ : IsCoprime Q y) (hy : y.natDegree+40000*s ≤ 21*n) :
    Twisted (21*n) s H Q q (fun x => mu a * mu (F+N*x^3)) := by
  have hn := r.ne hl
  have hf : F ∈ M (n-a.natDegree) := by simpa using r.members (hm 0 (vZero _))
  have hc' := hc.of_isCoprime_of_dvd_right (show N ∣ L by rw [r.step]; exact dvd_mul_left _ _)
  have he' := cubic_symbol (H := H) hq hsq (right_ne_zero_of_mul (he ▸ hw)) hc' hs hQ hy F
  have h₁ := he'.scale (prod_small (pellet_le F (wr N F)) (Jc_small N F))
  refine (h₁.scale (mu_le a)).congr ?_
  intro x hx
  rw [wr_phase hn r.cop hw hf x (r.members (hm x hx)),he]

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Joint estimate along a short cubic orbit, with one distinguished
large prime from the flat coordinate.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s H : ℕ} {P L N F a W Q q p y : R} {B : R → ℝ}

theorem rough_weaken {i j : ℕ} (h : Rough j Q) (he : i ≤ j) : Rough i Q :=
  fun _ hi hp => he.trans (h _ hi hp)

theorem smooth_raise {i j : ℕ} (h : Smooth i Q) (he : i ≤ j) : Smooth j Q :=
  fun _ hi hp => (h _ hi hp).trans_le he

structure Orbit (n s H : ℕ) (P L a F N p : R) : Prop extends Remove P L a F N where
  nonzero : L ≠ 0
  short : L.natDegree ≤ 20*n
  members0 : ∀ x ∈ V H, P+L*x^3 ∈ M n
  wr_ne : wr N F ≠ 0
  simple : SimpleLarge s L (wr N F)
  distinguished : p ∈ primes (30000*s)
  apart : ¬p ∣ wr L P
  min : 1000000*s ≤ H
  max : H ≤ n
  range : (wr N F).natDegree+630000*s ≤ 4*H

theorem Orbit.control (o : Orbit n s H P L a F N p) (hd : q ∣ wr N F)
    (hr : Rough (40000*s) q) (hm : q.Monic) (hsq : Squarefree q) :
    Target n s (q*p) ∧ IsCoprime q p ∧ IsCoprime p a ∧ IsCoprime p (wr N F) ∧
      30000*s ≤ (q*p).natDegree ∧ (q*p).natDegree+600000*s ≤ 4*H := by
  obtain ⟨h₁,h₂,h₃⟩ := prime_mem.mp o.distinguished
  have hcop : IsCoprime p (wr L P) := (h₃.isRelPrime_iff_not_dvd.mpr o.apart).isCoprime
  rw [o.toRemove.wr,IsCoprime.mul_right_iff,IsCoprime.pow_right_iff (by decide)] at hcop
  have hc := (hcop.2.of_isCoprime_of_dvd_right hd).symm
  have hd' := natDegree_le_of_dvd hd o.wr_ne
  have he := o.range
  have hp := o.max
  have hy := (hm.natDegree_mul h₁).trans (congrArg (q.natDegree+·) h₂)
  refine ⟨⟨hm.mul h₁,squarefree_mul_iff.mpr ⟨hc.isRelPrime,hsq,h₃.squarefree⟩,by omega,?_⟩,
    hc,hcop.1,hcop.2,by omega,by omega⟩
  exact (rough_weaken hr (by omega : 30000*s ≤ 40000*s)).mul (irred_rough h₃ h₂.ge)

def approximant (a F N y : R) (B : R → ℝ) (x : R) :=
  mu a * mu (F+N*x^3) * permitted (F+N*x^3) y * B x

theorem Orbit.main (o : Orbit n s H P L a F N p) (d : Funds n k b s)
    (hy : y ∣ a) (hs : Smooth (40000*s) y)
    (hb : ∀ Q, Q ≠ 0 → Rough (30000*s) Q → Twisted (21*n) s H Q p B) :
    3^(10000*(b*k))*|∑ x ∈ V H, approximant a F N y B x| ≤ (3:ℝ)^H := by
  obtain ⟨q,u,he,hm,hr,hq,hc,hu⟩ := o.simple.cut o.wr_ne d.pos
  have hd : q ∣ wr N F := ⟨_,he⟩
  obtain ⟨ht,h₁,h₂,h₃,h₄,h₅⟩ := o.control hd hr hm hq
  have hs' := d.large
  have hh := o.max
  have hg := o.range
  have h₆ := (natDegree_le_of_dvd (dvd_mul_left u q) (show q*u ≠ 0 by rw [← he]; exact o.wr_ne))
  rw [← he] at h₆
  have h₇ : IsCoprime (q*p) u := (hr.cop hm.ne_zero hu).mul_left
    (h₃.of_isCoprime_of_dvd_right ⟨q,he.trans (mul_comm q u)⟩)
  have h₈ := symbol_mu o.toRemove o.nonzero o.members0 o.wr_ne he hm hq hc hu h₇ (by omega)
  have ha : a ∣ L := ⟨_,o.step⟩
  have hc' : IsCoprime (q*p) y := ((hc.of_isCoprime_of_dvd_right ha).mul_left h₂
    ).of_isCoprime_of_dvd_right hy
  have hd' := (natDegree_le_of_dvd (hy.trans ha) o.nonzero).trans o.short
  have h₉ := (permitted_factors (respects_cube F N)).modular (ne_zero_of_dvd_ne_zero o.mon.ne_zero hy)
    hs hc' (by omega : y.natDegree+40000*s ≤ 21*n)
  have h₀ := hb _ ht.mon.ne_zero ht.large
  exact Twisted.bound d ht h₄ h₅ o.min o.max ((h₈.extra h₉).combine h₀
    hm.ne_zero (prime_mem.mp o.distinguished).1.ne_zero h₁) (by omega)

theorem orbit_bound (o : Orbit n s H P L a F N p) (d : Funds n k b s)
    (hb : ∀ Q, Q ≠ 0 → Rough (30000*s) Q → Twisted (21*n) s H Q p B)
    (hu : ∀ x, |B x| ≤ 1) :
    3^(9000*(b*k))*|∑ x ∈ V H, mu (P+L*x^3) * B x| ≤ (3:ℝ)^H := by
  obtain ⟨v,y,he,hm,hr,hs⟩ := rough_part o.mon.ne_zero (by have := d.pos; omega : 0 < 40000*s)
  have hv : v ∣ a := ⟨_,he⟩
  have hy : y ∣ a := ⟨_,he.trans (mul_comm ..)⟩
  have hh := (natDegree_le_of_dvd (hv.trans (show a ∣ L from ⟨_,o.step⟩)) o.nonzero).trans o.short
  let f := approximant a F N y B
  have hf (x : R) (_ : x ∈ V H) : |f x| ≤ 1 :=
    prod_small (prod_small (prod_small (mu_le _) (mu_le _)) (permitted_le _ _)) (hu x)
  have ht (x : R) (hx : x ∈ V H) : mu (P+L*x^3) * B x =
      f x * (if IsCoprime (F+N*x^3) v then 1 else 0) := by
    rw [o.toRemove.mu (o.members0 x hx)]
    change _ = approximant a F N y B x * permitted (F+N*x^3) v
    rw [show permitted (F+N*x^3) a = _ from
      (congrArg (permitted (F+N*x^3)) he).trans (permitted_mul ..),approximant]
    ring
  rw [sum_congr rfl ht]
  have h₁ := d.bk
  have h₂ := o.min
  have h₃ : 0 < b*k := Nat.mul_pos d.bpos (by have := d.small.big; omega)
  exact restore _ hf (gain (o.main d hy hs hb) (by omega))
    ((mask_hits d.toScales hm.ne_zero hh hr (by omega) o.cop).trans (nPow (by omega))) (by omega)

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
The flat symbol on a weighted orbit. The first slot survives division
by the content of the direction.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s H N D r : ℕ} {d v p Q : R} {w z : Pt} {f : FlatThree.Frame}

def unsteady (H : ℕ) (w z : Pt) := w.2 ≠ 0 ∧ z.2 ∈ V (w.2.natDegree+H)

theorem unsteady_count (a : Zone n k b s (N/3) D r) (hw : Dir d r s w) (v : R) :
    ((sol N d v).filter (unsteady (N/3-r-1000*s) w)).card *
      3^(1000*s) ≤ (sol N d v).card := by
  let H := N/3-r-1000*s
  have ht := a.space
  refine shift_average _ _ (V (1000*s)) (fun u => scale (X^H*u) w) (vCard _) ?_
    (j := 0) ?_ le_rfl
  · intro z hz u hu
    exact hw.act hz (vMul (natDegree_X_pow _).le hu le_rfl) (by unfold H; omega)
  intro z _
  rw [pow_zero]
  refine card_le_one.mpr fun x hx y hy => ?_
  have hn := (mem_filter.mp hx).2.1
  exact one_small (y := z.2) (pow_ne_zero H X_ne_zero) hn
    (by rw [natDegree_X_pow,add_comm]) (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2

theorem Dir.toFrame (h : Dir d r s w) :
    ∃ f : FlatThree.Frame, w = f.w ∧ f.g.natDegree ≤ 10*s := by
  obtain ⟨u,t,hu,he⟩ := primitive h.ne
  exact ⟨⟨u,t,common w,hu,common_mon h.ne⟩,he,h.content⟩

theorem frame_formula (hg : ∀ x ∈ V H, G (z+scale x f.w) ∈ M N)
    (hy : f.y z ≠ 0) (hs : ¬unsteady H f.w z) {x : R} (hx : x ∈ V H) :
    mu (G (z+scale x f.w)) =
      coeffSign f z * (Jc (f.x z+f.g*x) (f.y z) : ℝ) := by
  have hu : ¬ unstable H f z := fun h => hs ⟨mul_ne_zero f.gn h.1,h.2⟩
  have hz : z.2 ≠ 0 := by simpa only [scale_zero,add_zero] using
    (stable_shift hu hy (vZero _)).1
  have hm : G z ∈ M N := by simpa only [scale_zero,add_zero] using hg _ (vZero _)
  obtain ⟨hn,hc⟩ := stable_shift hu hy hx
  have he := f.y_shift z x
  rw [mu_sign f (mMem.mp (hg _ hx)).1 (by rwa [he]) hn,
    coeff_eq hc hn hz he (same_monic (hg _ hx) hm),he,f.x_shift]

theorem distinguished_y (hs : 0 < s) (hf : f.g.natDegree ≤ 10*s)
    (hy : area f.w z ≠ 0) (hp : p ∈ primes (30000*s)) {y : R}
    (he : area f.w z = p*y) (hu : Smooth (30000*s) y) :
    f.y z ≠ 0 ∧ IsCoprime p f.g ∧ ∃ u, f.y z = p*u ∧ u ≠ 0 ∧ Smooth (30000*s) u := by
  obtain ⟨hm,hp',hi⟩ := prime_mem.mp hp
  have hg : IsCoprime p f.g := (hi.isRelPrime_iff_not_dvd.mpr
    (fun h => by have := natDegree_le_of_dvd h f.gn; omega)).isCoprime
  have ht : area f.w z = f.g*f.y z := area_sc _ _ _
  rw [ht] at he hy
  have hn := right_ne_zero_of_mul hy
  obtain ⟨u,hv⟩ := hg.dvd_of_dvd_mul_left (show p ∣ f.g*f.y z from ⟨y,he⟩)
  have hx : y = f.g*u := by
    apply mul_left_cancel₀ hm.ne_zero
    rw [← he,hv]
    ring
  exact ⟨hn,hg,u,hv,right_ne_zero_of_mul (hv ▸ hn),hu.dvd (by rw [hx]; exact dvd_mul_left _ _)⟩

theorem flat_term (a : Zone n k b s (N/3) D r) (ho : ok N) (hw : Dir d r s w)
    (hz : z ∈ sol N d v) (hh : r+H ≤ N/3) (hs : ¬unsteady H w z)
    (hy : area w z ≠ 0) (hp : p ∈ primes (30000*s))
    {y : R} (he : area w z = p*y) (hu : Smooth (30000*s) y)
    (Q : R) (hn : Q ≠ 0) (hr : Rough (30000*s) Q) :
    Twisted (21*n) s H Q p (fun x => mu (G (z+scale x w))) := by
  obtain ⟨f,rfl,hf⟩ := hw.toFrame
  obtain ⟨h₁,h₂,u,h₃,h₄,h₅⟩ := distinguished_y a.pos hf hy hp he hu
  have h₆ : u ∣ area f.w z := by
    rw [show area f.w z = f.g*f.y z from area_sc _ _ _,h₃]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hd := ((natDegree_le_of_dvd h₆ hy).trans (hw.area_le hz)).trans a.room
  have hg (x : R) (hx : x ∈ V H) : G (z+scale x f.w) ∈ M N :=
    (G_box ho).mpr (sol_mem.mp (hw.act hz hx hh)).1
  have hm := (prime_mem.mp hp).1
  have ht := affine_symbol (H := H) hm.ne_zero h₄ h₂
    (smooth_raise h₅ (by omega : 30000*s ≤ 40000*s)) (hr.cop hn h₅)
    (by have := a.large; omega : u.natDegree+40000*s ≤ 21*n) hm (f.x z)
  refine (ht.scale (coeff_small f z)).congr ?_
  intro x hx
  rw [frame_formula hg h₁ hs hx,h₃]

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Non-flat translates. The second derivative detects precisely the
obstruction to being in the two-coordinate slice.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s N D r l : ℕ} {Z c d h v : R} {e : ZMod 3} {w z : Pt}

def second (h : R) := derivative (derivative h)

theorem second_ne (hh : ∃ i : ℕ, i % 3 = 2 ∧ h.coeff i ≠ 0) : second h ≠ 0 := by
  obtain ⟨i,hi,hc⟩ := hh
  let j := i/3
  have he : i = 3*j+1+1 := by unfold j; omega
  intro hn
  have hg := congrArg (fun f : R => f.coeff (3*j)) hn
  dsimp [second] at hg
  rw [coeff_derivative,coeff_derivative,← he] at hg
  have h₀ : ((3*j:ℕ) : ZMod 3) = 0 := by
    rw [Nat.cast_mul,CharP.cast_eq_zero (ZMod 3) 3,zero_mul]
  rw [Nat.cast_add,Nat.cast_one,h₀,zero_add,mul_one] at hg
  exact (by decide : (1:ZMod 3)+1 ≠ 0) ((mul_eq_zero.mp hg).resolve_left hc)

structure Curved (n : ℕ) (Z h : R) : Prop where
  okn : ok n
  zn : Z ≠ 0
  zd : Z.natDegree = 0
  inv : Z * Z = 1
  hn : h ≠ 0
  hd : h.natDegree ≤ n
  shape : second h ≠ 0
  direct : ∀ P ∈ M n, Z*P+h ∈ M n
  back : ∀ F ∈ M n, Z*(F-h) ∈ M n

theorem curved (ho : ok n) (he : e ≠ 0) (hh : valid n e h) (hf : second h ≠ 0) :
    Curved n (C e) h := by
  have hd : h.natDegree ≤ n := hh.elim (fun h => h.2.2.le) (fun h => h.2.1)
  refine ⟨ho,C_ne_zero.mpr he,natDegree_C _,?_,?_,hd,hf,?_,?_⟩
  · rw [← C_mul,show e*e = 1 by rcases hh with h|h <;> simp [h.1],map_one]
  · rcases hh with h'|h'
    · exact h'.2.1
    intro hz
    have := h'.2.2
    rw [hz,coeff_zero] at this
    exact (by decide : (0 : ZMod 3) ≠ 2) this
  · intro P hP
    rw [mCoeff] at hP ⊢
    refine ⟨?_,fun i hi => ?_⟩
    · rw [coeff_add,coeff_C_mul,hP.1]
      rcases hh with h'|h'
      · rw [h'.1,coeff_eq_zero_of_natDegree_lt h'.2.2]; simp
      · rw [h'.1,h'.2.2]; decide
    rw [coeff_add,coeff_C_mul,hP.2 i hi,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),mul_zero,add_zero]
  · intro F hF
    rw [mCoeff] at hF ⊢
    refine ⟨?_,fun i hi => ?_⟩
    · rw [coeff_C_mul,coeff_sub,hF.1]
      rcases hh with h'|h'
      · rw [h'.1,coeff_eq_zero_of_natDegree_lt h'.2.2]; simp
      · rw [h'.1,h'.2.2]; decide
    rw [coeff_C_mul,coeff_sub,hF.2 i hi,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),sub_zero,
      mul_zero]

theorem Curved.cube (ht : Curved n Z h) : Z^3 = Z := by
  rw [show Z^3 = Z*Z*Z by ring,ht.inv,one_mul]

theorem Curved.fwd (ht : Curved n Z h) (P : R) : Z*(Z*P+h-h) = P := by
  rw [add_sub_cancel_right,← mul_assoc,ht.inv,one_mul]

theorem Curved.rev (ht : Curved n Z h) (P : R) : Z*(Z*(P-h))+h = P := by
  rw [← mul_assoc,ht.inv,one_mul,sub_add_cancel]

theorem Curved.der (a : Curved n Z h) : derivative Z = 0 := by
  rw [eq_C_of_natDegree_eq_zero a.zd,derivative_C]

theorem Curved.sdeg (a : Curved n Z h) : (second h).natDegree ≤ n := by
  have h₁ := natDegree_derivative_le h
  have h₂ := natDegree_derivative_le (derivative h)
  have := a.hd
  unfold second
  omega

def source (Z c h : R) (z : Pt) := Z*(c^3*G z-h)
def stepL (Z c : R) (w : Pt) := Z*c^3*G w
def intercept (c h : R) (w z : Pt) := c^3*area w z^3-wr (G w) h

theorem source_move (Z c h : R) (w z : Pt) (x : R) :
    source Z c h (z+scale x w) = source Z c h z + stepL Z c w*x^3 := by
  rw [source,source,G_add,G_scale,stepL]
  ring

theorem Curved.wronskian (a : Curved n Z h) (c : R) (w z : Pt) :
    wr (stepL Z c w) (source Z c h z) = c^3*intercept c h w z := by
  rw [stepL,mul_assoc Z,source,wr_common,show Z^2 = 1 by rw [pow_two,a.inv],one_mul,
    intercept,area_cube,wr,wr,derivative_sub,derivative_mul,deriv_cube,deriv_G,
    derivative_mul,deriv_cube,deriv_G]
  ring

theorem wr_second (w : Pt) (h : R) :
    derivative (wr (G w) h) = G w*second h := by
  rw [wr,derivative_sub,derivative_mul,derivative_mul,deriv_G,deriv_cube,second]
  ring

theorem Curved.un (a : Curved n Z h) (hw : w ≠ 0) : wr (G w) h ≠ 0 := by
  intro he
  exact mul_ne_zero (G_ne hw) a.shape ((wr_second w h).symm.trans
    (by rw [he,map_zero]))

theorem Curved.derived (a : Curved n Z h) (c : R) (w z : Pt) :
    derivative (wr (stepL Z c w) (source Z c h z)) = - (c^3*G w*second h) := by
  rw [a.wronskian,intercept,derivative_mul,deriv_cube,derivative_sub,derivative_mul,
    deriv_cube,deriv_cube,wr_second]
  ring

theorem Curved.wn (a : Curved n Z h) (hc : c ≠ 0) (hw : w ≠ 0) (z : Pt) :
    wr (stepL Z c w) (source Z c h z) ≠ 0 := by
  intro he
  have hn := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hc) (G_ne hw)) a.shape
  exact (neg_ne_zero.mpr hn) ((a.derived c w z).symm.trans (by rw [he,map_zero]))

theorem wr_le (x y : R) : (wr x y).natDegree ≤ x.natDegree+y.natDegree := by
  unfold wr
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le_of_le le_rfl ((natDegree_derivative_le _).trans (Nat.sub_le _ _))
  · exact natDegree_mul_le_of_le ((natDegree_derivative_le _).trans (Nat.sub_le _ _)) le_rfl

theorem sq_der {p v : R} (h : p^2 ∣ v) : p ∣ derivative v := by
  obtain ⟨t,rfl⟩ := h
  rw [derivative_mul,pow_two,derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

theorem cube_der {p v : R} (h : p^3 ∣ v) : p^2 ∣ derivative v := by
  obtain ⟨t,rfl⟩ := h
  rw [derivative_mul,deriv_cube,zero_mul,zero_add]
  exact dvd_mul_of_dvd_left (pow_dvd_pow p (by decide : 2 ≤ 3)) _

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Geometry of a fibre with short cube content.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

structure Panel (n k b s N D r : ℕ) (Z h c d v : R) : Prop where
  zone : Zone n k b s (N/3) D r
  offset : Curved n Z h
  base : Base D s d v
  gcd : Touch d (second h) (10*s)
  mon : c.Monic
  small : c.natDegree ≤ 100*k
  deg : N+3*c.natDegree = n
  div : ∀ z ∈ sol N d v, d ∣ source Z c h z

def lengthH (N r s : ℕ) := N/3-r-1000*s

variable {n k b s N D r : ℕ} {Z c d h v p a F M : R} {w z u : Pt}

theorem Panel.ok (t : Panel n k b s N D r Z h c d v) : FlatThree.ok N := by
  have he := t.deg
  rw [show N = n-3*c.natDegree by omega]
  exact ok_sub t.offset.okn (by omega)

theorem Panel.point (t : Panel n k b s N D r Z h c d v) (hz : z ∈ sol N d v) :
    source Z c h z ∈ FlatThree.M n := by
  have he := t.deg
  have hc : c ∈ FlatThree.M c.natDegree := mMem.mpr ⟨t.mon,rfl⟩
  have hg := (G_box t.ok).mpr (sol_mem.mp hz).1
  rw [show N = n-3*c.natDegree by omega] at hg
  exact t.offset.back _ (peel_monic hc hg (by omega))

theorem Panel.span (t : Panel n k b s N D r Z h c d v) :
    r + lengthH N r s ≤ N/3 ∧ 1000000*s ≤ lengthH N r s ∧ lengthH N r s ≤ n := by
  have := t.zone.space
  have := t.zone.upper
  unfold lengthH
  omega

theorem Panel.orbit_mem (t : Panel n k b s N D r Z h c d v) (hw : Dir d r s w)
    (hz : z ∈ sol N d v) (x : R) (hx : x ∈ V (lengthH N r s)) :
    source Z c h z + stepL Z c w*x^3 ∈ FlatThree.M n := by
  rw [← source_move]
  exact t.point (hw.act hz hx t.span.1)

theorem Panel.step_ne (t : Panel n k b s N D r Z h c d v) (hw : Dir d r s w) :
    stepL Z c w ≠ 0 :=
  mul_ne_zero (mul_ne_zero t.offset.zn (pow_ne_zero 3 t.mon.ne_zero)) (G_ne hw.ne)

theorem Panel.step_deg (t : Panel n k b s N D r Z h c d v) (hw : Dir d r s w) :
    (stepL Z c w).natDegree ≤ 3*c.natDegree+3*r+1 := by
  have h₁ := G_degree w
  have h₂ := hw.upper
  rw [stepL,natDegree_mul (mul_ne_zero t.offset.zn (pow_ne_zero 3 t.mon.ne_zero)) (G_ne hw.ne),
    natDegree_mul t.offset.zn (pow_ne_zero 3 t.mon.ne_zero),t.offset.zd,natDegree_pow]
  omega

theorem Panel.step_bound (t : Panel n k b s N D r Z h c d v) (hw : Dir d r s w) :
    (stepL Z c w).natDegree ≤ 20*n := by
  have := t.zone.room
  have := t.zone.small.pos
  have := t.deg
  exact (t.step_deg hw).trans (by omega)

theorem Panel.removed (t : Panel n k b s N D r Z h c d v) (hw : Dir d r s w)
    (hz : z ∈ sol N d v) (he : Remove (source Z c h z) (stepL Z c w) a F M) :
    d ∣ a := by
  have hl : d ∣ stepL Z c w := dvd_mul_of_dvd_right hw.div _
  have hp := t.div _ hz
  rw [he.base] at hp
  rw [he.step] at hl
  obtain ⟨x,y,hxy⟩ := he.cop
  rw [show a = x*(a*M)+y*(a*F) by linear_combination -a*hxy]
  exact dvd_add (dvd_mul_of_dvd_right hl _) (dvd_mul_of_dvd_right hp _)

theorem Panel.room (t : Panel n k b s N D r Z h c d v) (hw : Dir d r s w)
    (hz : z ∈ sol N d v) (he : Remove (source Z c h z) (stepL Z c w) a F M) :
    (wr M F).natDegree+630000*s ≤ 4*lengthH N r s := by
  have hn := t.offset.wn t.mon.ne_zero hw.ne z
  have hc := wr_le (stepL Z c w) (source Z c h z)
  rw [he.wr] at hn hc
  rw [natDegree_mul (pow_ne_zero 2 he.mon.ne_zero) (right_ne_zero_of_mul hn),
    natDegree_pow,(mMem.mp (t.point hz)).2] at hc
  have hd := natDegree_le_of_dvd (t.removed hw hz he) he.mon.ne_zero
  rw [t.base.deg] at hd
  have := t.step_deg hw
  have := t.small
  have := t.deg
  have := t.zone.sk
  have := t.zone.pos
  have := t.zone.radius
  have := t.zone.level
  unfold lengthH
  omega

theorem Panel.small_c (t : Panel n k b s N D r Z h c d v) (hp : 30000*s ≤ p.natDegree) :
    ¬p ∣ c := by
  intro h'
  have := natDegree_le_of_dvd h' t.mon.ne_zero
  have := t.small
  have := t.zone.sk
  have := t.zone.pos
  omega

theorem Panel.transverse (t : Panel n k b s N D r Z h c d v) (hw : Dir d r s w)
    (hu : Dir d r s u) (ha : area w u ≠ 0) (hi : Irreducible p)
    (hp : 30000*s ≤ p.natDegree) (hd : ¬p ∣ d) : ¬p ∣ area w u := by
  obtain ⟨⟨q,hq⟩,_,hh⟩ := hw.det hu t.base ha
  rw [hq] at ha hh ⊢
  intro he
  have hl := (hi.prime.dvd_or_dvd he).resolve_left hd
  have := natDegree_le_of_dvd hl (right_ne_zero_of_mul ha)
  rw [natDegree_mul t.base.sf.ne_zero (right_ne_zero_of_mul ha),t.base.deg] at hh
  have := t.zone.radius
  have := t.zone.pos
  omega

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Exceptional orbits at the large primes. All counts take place
inside the original congruence fibre.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s N D r i j l : ℕ} {Z c d h v p a F : R} {w z u : Pt}

def incident (s : ℕ) (d a y : R) :=
  ∃ p : R, p ∣ a ∧ 30000*s ≤ p.natDegree ∧ (Irreducible p ∧ ¬p ∣ d) ∧ p ∣ y

def excise (N r s : ℕ) (c h d : R) (w z : Pt) :=
  unsteady (lengthH N r s) w z ∨ incident s d (wr (G w) h) (area w z) ∨
    incident s d (G w*second h) (intercept c h w z)

theorem rare_or {A : Type} {S : Finset A} {P Q : A → Prop}
    [DecidablePred P] [DecidablePred Q] (hp : (S.filter P).card*3^i ≤ S.card)
    (hq : (S.filter Q).card*3^j ≤ S.card) (hi : l+1 ≤ i) (hj : l+1 ≤ j) :
    (S.filter (fun a => P a ∨ Q a)).card*3^l ≤ S.card := by
  classical
  have he : S.filter (fun x => P x ∨ Q x) ⊆ (S.filter P) ∪ (S.filter Q) := by
    intro x hx
    obtain ⟨h,h'|h'⟩ := mem_filter.mp hx
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h,h'⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨h,h'⟩))
  refine (Nat.mul_le_mul_right _ ((card_le_card he).trans (card_union_le ..))).trans ?_
  have h₁ := (Nat.mul_le_mul_left _ (nPow hi)).trans hp
  have h₂ := (Nat.mul_le_mul_left _ (nPow hj)).trans hq
  rw [pow_succ,← mul_assoc] at h₁ h₂
  rw [add_mul]
  omega

theorem Panel.incidents (t : Panel n k b s N D r Z h c d v) (hu : Dir d r s u)
    (ha : a ≠ 0) (hh : a.natDegree ≤ 20*n) (g : Pt → R)
    (hg : ∀ p : R, Irreducible p → ¬p ∣ d → 30000*s ≤ p.natDegree → ∀ z : Pt, ∀ x y : R,
      p ∣ g (z+scale x u) - g (z+scale y u) → p ∣ x-y) :
    ((sol N d v).filter (fun z => incident s d a (g z))).card * 3^(20000*s) ≤ (sol N d v).card := by
  have hl := t.span.2.1
  refine shift_average _ _ (V (lengthH N r s)) (fun x => scale x u) (vCard _)
    (fun _ hz _ hx => hu.act hz hx t.span.1) (j := lengthH N r s-20000*s) ?_ (by omega)
  intro z _
  exact prime_hits t.zone.toScales ha hh (filter_subset _ _) (by omega)
    (fun p => Irreducible p ∧ ¬p ∣ d) (fun x => g (z+scale x u))
    (fun _ hx => (mem_filter.mp hx).2)
    (fun _ _ hp hi x y hx hy => hg _ hi.1 hi.2 hp z x y (dvd_sub hx hy))

theorem Panel.exceptional (t : Panel n k b s N D r Z h c d v)
    (hw : Dir d r s w) (hu : Dir d r s u) (ha : area w u ≠ 0) :
    ((sol N d v).filter (excise N r s c h d w)).card * 3^(500*s) ≤ (sol N d v).card := by
  have h₁ := t.zone.room
  have h₂ := t.zone.small.pos
  have h₃ := t.zone.pos
  have h₄ := (G_degree w).trans (show 3*height w+1 ≤ 4*n by have := hw.upper; omega)
  have hA := t.offset.hd
  have hB := t.offset.sdeg
  have hU := (wr_le (G w) h).trans (by omega : (G w).natDegree+h.natDegree ≤ 20*n)
  have hV : (G w*second h).natDegree ≤ 20*n := natDegree_mul_le.trans (by omega)
  have h₀ := unsteady_count t.zone hw v
  have h₅ : ((sol N d v).filter (fun z => incident s d (wr (G w) h) (area w z))).card *
      3^(20000*s) ≤ (sol N d v).card := by
    refine t.incidents hu (t.offset.un hw.ne) hU (area w) ?_
    intro p hi hd hp z x y he
    rw [area_add,area_add,area_scale,area_scale,add_sub_add_left_eq_sub,← sub_mul] at he
    exact (hi.prime.dvd_or_dvd he).resolve_right (t.transverse hw hu ha hi hp hd)
  have h₆ : ((sol N d v).filter
      (fun z => incident s d (G w*second h) (intercept c h w z))).card *
      3^(20000*s) ≤ (sol N d v).card := by
    refine t.incidents hu (mul_ne_zero (G_ne hw.ne) t.offset.shape) hV (intercept c h w) ?_
    intro p hi hd hp z x y he
    rw [intercept,intercept,sub_sub_sub_cancel_right,← mul_sub,← sub_pow_char,
      area_add,area_add,area_scale,area_scale,add_sub_add_left_eq_sub,← sub_mul,← mul_pow] at he
    have hx := (hi.prime.dvd_or_dvd (hi.prime.dvd_of_dvd_pow he)).resolve_left (t.small_c hp)
    exact (hi.prime.dvd_or_dvd hx).resolve_right (t.transverse hw hu ha hi hp hd)
  unfold excise
  convert! rare_or (l := 500*s) h₀ (rare_or (l := 1000*s) h₅ h₆ (by omega) (by omega)) (by omega) (by omega) using 3
  congr 1

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Large primes on a surviving orbit. Primes of the modulus already
account for two copies in the unreduced Wronskian.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s N D r : ℕ} {Z c d h v p a F M : R} {w z : Pt}

theorem Panel.pIntercept (t : Panel n k b s N D r Z h c d v)
    (hi : Irreducible p) (hp : 30000*s ≤ p.natDegree)
    (hv : p ∣ wr (stepL Z c w) (source Z c h z)) : p ∣ intercept c h w z := by
  rw [t.offset.wronskian] at hv
  exact (hi.prime.dvd_or_dvd hv).resolve_left
    (fun h => t.small_c hp (hi.prime.dvd_of_dvd_pow h))

theorem Panel.apart (t : Panel n k b s N D r Z h c d v)
    (hw : Dir d r s w) (hz : z ∈ sol N d v) (he : ¬excise N r s c h d w z)
    (hi : Irreducible p) (hp : 30000*s ≤ p.natDegree) (ha : p ∣ area w z) :
    ¬p ∣ wr (stepL Z c w) (source Z c h z) := by
  intro hv
  have hm : ¬p ∣ d := by
    intro hd
    have := hw.cross t.base hz p hd ha
    have := t.zone.pos
    omega
  have hu := t.pIntercept hi hp hv
  have hd : p ∣ wr (G w) h :=
    (dvd_sub_right (dvd_mul_of_dvd_right (dvd_pow ha (by decide : 3 ≠ 0)) _)).mp hu
  exact he (.inr (.inl ⟨p,hd,hp,⟨hi,hm⟩,ha⟩))

theorem Panel.step_simple (t : Panel n k b s N D r Z h c d v)
    (hw : Dir d r s w) (hi : Irreducible p) (hp : 30000*s ≤ p.natDegree)
    (hd : p ∣ d) : ¬p^2 ∣ c^3*G w*second h := by
  have hs := t.zone.pos
  have hc : IsCoprime p c := hi.coprime_iff_not_dvd.mpr (t.small_c hp)
  have ht : IsCoprime p (second h) := hi.coprime_iff_not_dvd.mpr
    (fun he => by have := t.gcd p hd he; omega)
  intro hv
  have hh : p^2 ∣ G w := hc.pow_left.pow_right.dvd_of_dvd_mul_left
    (ht.pow_left.dvd_of_dvd_mul_right hv)
  have hu := sq_der hh
  rw [deriv_G] at hu
  have := hw.lower_gcd t.base.sf p hd (hi.prime.dvd_of_dvd_pow hu)
  omega

theorem Panel.cancelled (t : Panel n k b s N D r Z h c d v)
    (hw : Dir d r s w) (hz : z ∈ sol N d v) (hr : Remove (source Z c h z) (stepL Z c w) a F M)
    (hi : Irreducible p) (hp : 30000*s ≤ p.natDegree) (hv : p ∣ wr M F) : ¬p ∣ d := by
  intro hd
  have ha := hd.trans (t.removed hw hz hr)
  have hh : p^3 ∣ wr (stepL Z c w) (source Z c h z) := by
    rw [hr.wr,pow_succ p 2]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd ha _) hv
  have h₀ := cube_der hh
  rw [t.offset.derived,dvd_neg] at h₀
  exact t.step_simple hw hi hp hd h₀

theorem Panel.simple (t : Panel n k b s N D r Z h c d v)
    (hw : Dir d r s w) (hz : z ∈ sol N d v) (he : ¬excise N r s c h d w z)
    (hr : Remove (source Z c h z) (stepL Z c w) a F M) :
    SimpleLarge s (stepL Z c w) (wr M F) := by
  intro p hi hp' hv
  have hp : 30000*s ≤ p.natDegree := by omega
  have hd := t.cancelled hw hz hr hi hp hv
  have hh := t.pIntercept hi hp (show p ∣ wr (stepL Z c w) (source Z c h z) by
    rw [hr.wr]; exact dvd_mul_of_dvd_right hv _)
  have h₁ : ¬p ∣ G w*second h := fun h' => he (.inr (.inr ⟨p,h',hp,⟨hi,hd⟩,hh⟩))
  have h₂ : ¬p ∣ c^3 := fun h' => t.small_c hp (hi.prime.dvd_of_dvd_pow h')
  constructor
  · intro hL
    have h₃ : ¬p ∣ Z := fun h' => hi.not_isUnit (isUnit_of_dvd_unit h'
      (scalar_unit t.offset.zn t.offset.zd))
    exact h₁ (dvd_mul_of_dvd_left ((hi.prime.dvd_or_dvd hL).resolve_left
      (fun h' => h₂ ((hi.prime.dvd_or_dvd h').resolve_left h₃))) _)
  intro hs
  have h₃ := sq_der (show p^2 ∣ wr (stepL Z c w) (source Z c h z) by
    rw [hr.wr]; exact dvd_mul_of_dvd_right hs _)
  rw [t.offset.derived,dvd_neg,mul_assoc] at h₃
  exact h₁ ((hi.prime.dvd_or_dvd h₃).resolve_left h₂)

theorem Panel.clean (t : Panel n k b s N D r Z h c d v)
    (hw : Dir d r s w) (hz : z ∈ sol N d v) (he : ¬excise N r s c h d w z)
    (hr : Remove (source Z c h z) (stepL Z c w) a F M)
    (hp : p ∈ primes (30000*s)) (ha : p ∣ area w z) :
    Orbit n s (lengthH N r s) (source Z c h z) (stepL Z c w) a F M p := by
  have hh := t.offset.wn t.mon.ne_zero hw.ne z
  rw [hr.wr] at hh
  exact ⟨hr,t.step_ne hw,t.step_bound hw,t.orbit_mem hw hz,right_ne_zero_of_mul hh,
    t.simple hw hz he hr,hp,t.apart hw hz he (prime_mem.mp hp).2.2
      (prime_mem.mp hp).2.1.ge ha,t.span.2.1,t.span.2.2,t.room hw hz hr⟩

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Power saving throughout each retained congruence fibre.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s N D r : ℕ} {Z c d h v : R} {w z : Pt} {S : Finset Pt}

def pairTerm (Z c h : R) (z : Pt) := mu (source Z c h z) * mu (G z)

theorem pair_le (Z c h : R) (z : Pt) : |pairTerm Z c h z| ≤ 1 :=
  prod_small (mu_le _) (mu_le _)

theorem Panel.line (t : Panel n k b s N D r Z h c d v) (a : Funds n k b s)
    (hw : Dir d r s w) (hz : z ∈ sol N d v) (he : ¬excise N r s c h d w z)
    (ht : wt (N/3) r s w z ≠ 0) :
    3^(9000*(b*k))*|∑ x ∈ V (lengthH N r s), pairTerm Z c h (z+scale x w)| ≤
      (3:ℝ)^(lengthH N r s) := by
  obtain ⟨hn,p,y,hp,hy,hs⟩ := t.zone.support (hw.area_le hz) ht
  have h₁ := remove (mMem.mp (t.point hz)).1 (stepL Z c w)
  have h₂ := t.clean hw hz he h₁ hp ⟨y,hy⟩
  have h₃ : ¬unsteady (lengthH N r s) w z := fun h => he (.inl h)
  simp only [pairTerm,source_move]
  exact orbit_bound h₂ a (flat_term t.zone t.ok hw hz t.span.1 h₃ hn hp hy hs)
    (fun _ => mu_le _)

theorem Panel.wt_bound (t : Panel n k b s N D r Z h c d v)
    (hw : Dir d r s w) (hz : z ∈ sol N d v) :
    |wt (N/3) r s w z| ≤ 3^(2*(b*k)) :=
  (abs_of_nonneg (weight_pos _ _ _ _)).le.trans (t.zone.sup (hw.area_le hz))

theorem Panel.weighted (t : Panel n k b s N D r Z h c d v) (a : Funds n k b s)
    (c₀ : Spread d r s S) (hw : w ∈ S) :
    3^(1000*k+1)*|∑ z ∈ sol N d v, wt (N/3) r s w z * pairTerm Z c h z| ≤
      ((sol N d v).card:ℝ) := by
  obtain ⟨u,hu,ha⟩ := c₀.transverse a.pos hw
  have hf := c₀.all w hw
  have hk := a.small.big
  have hm : k ≤ b*k := Nat.le_mul_of_pos_left _ a.bpos
  have hb := a.bk
  refine orbit_save _ (excise N r s c h d w) (fun x => scale x w) (lengthH N r s)
    (fun _ hz _ hx => hf.act hz hx t.span.1) (t.exceptional hf (c₀.all _ hu) ha)
    (w := 2*(b*k)) (by omega) ?_ ?_
  · intro z hz
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pair_le ..)).trans (t.wt_bound hf hz)
  intro z hz he
  simp only [wt_self,← mul_sum]
  by_cases ht : wt (N/3) r s w z = 0
  · rw [ht,zero_mul,abs_zero,mul_zero]
    positivity
  rw [mul_comm (wt ..)]
  exact gain_mul (t.line a hf hz he ht) (t.wt_bound hf hz) (by omega)

theorem Panel.saving (t : Panel n k b s N D r Z h c d v) (a : Funds n k b s)
    (ha : ample d r s) :
    3^(1000*k)*|∑ z ∈ sol N d v, pairTerm Z c h z| ≤ (3:ℝ)^(size N-D) := by
  have hi : 1000*k+1 ≤ 20000*(b*k) := by
    have := a.small.big
    have := Nat.le_mul_of_pos_left k a.bpos
    omega
  have h := transfer t.zone t.base ha.spread (fun _ _ => pair_le Z c h _) hi
    (fun _ hw => t.weighted a ha.spread hw)
  rwa [sol_number t.zone t.base.mem t.base.sf,Nat.cast_pow,Nat.cast_ofNat] at h

end GenThree
end
end
