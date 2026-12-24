import Conjectures.TwinPrimes.F3bgcGeneralSliceSpectrumObstructions.Fibre
-- SPDX-License-Identifier: Apache-2.0

section
/-
SPDX-License-Identifier: Apache-2.0
Reduced modulus averages with fixed cube content.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s N D r j : ℕ} {Z c d h v : R} {z : Pt}

def reduced (N : ℕ) (Z c h d : R) :=
  ∑ z ∈ box N with d ∣ c^3*G z-h, pairTerm Z c h z

def eligible (c d : R) := Squarefree d ∧ IsCoprime d c

def amount (N : ℕ) (Z c h d : R) : ℝ :=
  if eligible c d then |reduced N Z c h d| else 0

theorem amount_nonneg (N : ℕ) (Z c h d : R) : 0 ≤ amount N Z c h d := by
  unfold amount
  split <;> simp

theorem residue_form (hd : d ∈ M D) (hc : IsCoprime d c) (h : R) :
    ∃ v, d ∣ h-c^3*v ∧ ∀ z, d ∣ c^3*G z-h ↔ d ∣ G z-v := by
  obtain ⟨v,_,hv⟩ := residue_inverse (mMem.mp hd).1 (hc.pow_right (n := 3)) h
  refine ⟨v,hv,fun z => ?_⟩
  have he : c^3*(G z-v) = c^3*G z-h+(h-c^3*v) := by ring
  constructor
  · intro ht
    exact hc.pow_right.dvd_of_dvd_mul_left (by rw [he]; exact dvd_add ht hv)
  intro ht
  exact (dvd_add_left hv).mp (he ▸ dvd_mul_of_dvd_right ht (c^3))

theorem reduced_eq (N : ℕ) (Z : R) (he : ∀ z, d ∣ c^3*G z-h ↔ d ∣ G z-v) :
    reduced N Z c h d = ∑ z ∈ sol N d v, pairTerm Z c h z := by
  rw [reduced,sol]
  exact sum_congr (filter_congr fun _ _ => he _) (fun _ _ => rfl)

theorem amount_upper (u : Zone n k b s (N/3) D r) (Z c h : R) (hd : d ∈ M D) :
    |amount N Z c h d| ≤ (3:ℝ)^(size N-D) := by
  rw [abs_of_nonneg (amount_nonneg ..),amount]
  split
  next he =>
    obtain ⟨v,_,hv⟩ := residue_form hd he.2 h
    rw [reduced_eq _ _ hv]
    refine (abs_sum_card _ _ (fun _ _ => pair_le ..)).trans ?_
    rw [sol_number u hd he.1,Nat.cast_pow,Nat.cast_ofNat]
  · positivity

def failed (s r : ℕ) (h d : R) := ¬ample d r s ∨ ¬Touch d (h*second h) (10*s)

theorem clean_count (u : Zone n k b s (N/3) D r) (t : Curved n Z h) :
    ((M D).filter (failed s r h)).card * 3^(4*s) ≤ (M D).card := by
  have h₁ := scarce_count u (filter_subset (fun d => ¬ample d r s) (M D))
    (fun _ hd => (mem_filter.mp hd).2)
  have h₂ := nontouch_count u.toScales (mul_ne_zero t.hn t.shape)
    (natDegree_mul_le.trans ((Nat.add_le_add t.hd t.sdeg).trans
      (by omega : n+n ≤ 20*n))) (filter_subset (fun d => ¬Touch d (h*second h) (10*s)) (M D))
    (fun _ hd => (mem_filter.mp hd).2)
  rw [← mCard D] at h₁ h₂
  have := u.pos
  unfold failed
  convert! rare_or (l := 4*s) h₁ h₂ (by omega) (by omega) using 3
  congr 1

theorem amount_good (f : Funds n k b s) (u : Zone n k b s (N/3) D r) (t : Curved n Z h)
    (hc : c.Monic) (hl : c.natDegree ≤ 100*k) (hn : N+3*c.natDegree = n)
    (hd : d ∈ M D) (hg : ¬failed s r h d) :
    3^(1000*k)*|amount N Z c h d| ≤ (3:ℝ)^(size N-D) := by
  rw [abs_of_nonneg (amount_nonneg ..),amount]
  split
  next he =>
    unfold failed at hg
    push Not at hg
    obtain ⟨v,ht,hv⟩ := residue_form hd he.2 h
    have hy : Touch d v (10*s) := by
      intro a ha hb
      have hh := (dvd_sub_left (dvd_mul_of_dvd_right hb (c^3))).mp (ha.trans ht)
      exact hg.2 _ ha (dvd_mul_of_dvd_left hh _)
    have hp : Panel n k b s N D r Z h c d v := by
      refine ⟨u,t,⟨hd,he.1,hy⟩,hg.2.dvd (dvd_mul_left _ _),hc,hl,hn,fun z hz => ?_⟩
      exact dvd_mul_of_dvd_right ((hv z).mpr (sol_mem.mp hz).2) _
    rw [reduced_eq _ _ hv]
    exact hp.saving f hg.1
  · rw [mul_zero]
    positivity

theorem reduced_estimate (f : Funds n k b s) (u : Zone n k b s (N/3) D r)
    (t : Curved n Z h) (hc : c.Monic) (hl : c.natDegree ≤ 100*k)
    (hn : N+3*c.natDegree = n) :
    3^(500*k)*(∑ d ∈ M D, amount N Z c h d) ≤ (3:ℝ)^(size N) := by
  have hk := f.small.big
  have hs := f.sk
  have h₁ (d : R) (hd : d ∈ M D) : |amount N Z c h d| ≤ 3^0*(3:ℝ)^(size N-D) := by
    rw [pow_zero,one_mul]
    exact amount_upper u _ _ _ hd
  have h₂ := sparse_sum (amount N Z c h) (failed s r h) (by positivity : (0:ℝ) ≤ 3^(size N-D))
    (clean_count u t) (w := 0) (g := 500*k) (by omega) h₁
    (fun _ hd he => gain (amount_good f u t hc hl hn hd he) (by omega))
  have ht : D ≤ size N := by have := u.level; have := size_low N; omega
  rwa [abs_of_nonneg (sum_nonneg (fun _ _ => amount_nonneg ..)),mCard,Nat.cast_pow,
    Nat.cast_ofNat,← pow_add,Nat.add_sub_of_le ht] at h₂

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Summing the reduced bounds. Modulus primes shared with the cube
content are retained in the divisibility condition on the shift.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s N D r j : ℕ} {Z c d h v g : R} {z : Pt}

def piece (N : ℕ) (Z c h d : R) :=
  ∑ z ∈ box N with d ∣ source Z c h z, pairTerm Z c h z

theorem Curved.dvd (t : Curved n Z h) (c d : R) (z : Pt) :
    d ∣ source Z c h z ↔ d ∣ c^3*G z-h := by
  constructor
  · intro hh
    have hg := dvd_mul_of_dvd_right hh Z
    rwa [source,← mul_assoc,t.inv,one_mul] at hg
  exact fun hh => dvd_mul_of_dvd_right hh _

theorem Curved.split (t : Curved n Z h) (hd : d ∈ sfM D) (c : R) (z : Pt) :
    d ∣ source Z c h z ↔ overlap d c ∣ h ∧ rest d c ∣ c^3*G z-h := by
  rw [t.dvd]
  have ho := (rest_props hd c).2
  have hc : IsCoprime (overlap d c) (rest d c) :=
    (squarefree_mul_iff.mp (by rw [ho]; exact (sfMem.mp hd).2)).1.isCoprime
  have hv : overlap d c ∣ c^3*G z := dvd_mul_of_dvd_left
    (dvd_pow (gcd_dvd_right d c) (by decide : 3 ≠ 0)) _
  rw [← dvd_sub_right hv]
  exact ⟨fun h' => ⟨(gcd_dvd_left d c).trans h',
    (show rest d c ∣ d from ⟨_,ho.symm.trans (mul_comm _ _)⟩).trans h'⟩,
    fun h' => ho ▸ hc.mul_dvd h'.1 h'.2⟩

theorem piece_le (t : Curved n Z h) (hc : c.Monic) (hd : d ∈ sfM D) (N : ℕ) :
    |piece N Z c h d| ≤ amount N Z c h (rest d c) := by
  have he : eligible c (rest d c) :=
    ⟨(sfMem.mp (rest_props hd c).1).2,rest_cop hd hc⟩
  by_cases hh : overlap d c ∣ h
  · rw [amount,ite_eq_left he]
    have h₁ : piece N Z c h d = reduced N Z c h (rest d c) := by
      exact sum_congr (filter_congr fun z _ => (t.split hd c z).trans
        (and_iff_right hh)) (fun _ _ => rfl)
    rw [h₁]
  have hf : piece N Z c h d = 0 := by
    refine sum_eq_zero fun z hz => ?_
    exact (hh ((t.split hd c z).mp (mem_filter.mp hz).2).1).elim
  rw [hf,abs_zero]
  exact amount_nonneg ..

theorem piece_sf (N D : ℕ) (Z c h : R) :
    (∑ d ∈ M D, |piece N Z c h d|) = ∑ d ∈ sfM D, |piece N Z c h d| := by
  refine (sum_subset (s₁ := sfM D) (s₂ := M D) (filter_subset _ _) ?_).symm
  intro d hd hn
  have hs : ¬Squarefree d := fun he => hn (sfMem.mpr ⟨hd,he⟩)
  rw [abs_eq_zero]
  refine sum_eq_zero fun z hz => ?_
  have hu : ¬Squarefree (source Z c h z) := fun hh =>
    hs (hh.squarefree_of_dvd (mem_filter.mp hz).2)
  rw [pairTerm,mu_sf,ite_eq_right hu,zero_mul]

theorem fixed_overlap (t : Curved n Z h) (hc : c.Monic) (g : R) (N D : ℕ) :
    (∑ d ∈ sfM D with overlap d c = g, |piece N Z c h d|) ≤
      ∑ e ∈ M (D-g.natDegree), amount N Z c h e := by
  let S := (sfM D).filter fun d => overlap d c = g
  let f := fun d => rest d c
  have hs : S.image f ⊆ M (D-g.natDegree) := by
    refine image_subset_iff.mpr fun d hd => ?_
    obtain ⟨h,he⟩ := mem_filter.mp hd
    rw [← he]
    exact (sfMem.mp (rest_props h c).1).1
  have he (d : R) (hd : d ∈ S) : g*f d = d := by
    obtain ⟨h,h'⟩ := mem_filter.mp hd
    rw [← h']
    exact (rest_props h c).2
  have hi : Set.InjOn f (S : Set R) :=
    fun x hx y hy hh => (he _ hx).symm.trans ((congrArg (g*·) hh).trans (he _ hy))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => amount_nonneg ..))
  rw [sum_image hi]
  exact sum_le_sum fun _ hd => piece_le t hc (mem_filter.mp hd).1 N

theorem piece_short (f : Funds n k b s) (t : Curved n Z h)
    (hD : 3*D+200000000*s ≤ 2*(n/3))
    (hc : c.Monic) (hl : c.natDegree ≤ 100*k) (hn : N+3*c.natDegree = n) :
    3^(400*k)*(∑ d ∈ M D, |piece N Z c h d|) ≤ (3:ℝ)^(size N) := by
  have hk := f.sk
  have hg (d : R) (hd : d ∈ sfM D) : overlap d c ∈ divs c :=
    (div_mem hc.ne_zero).mpr ⟨overlap_monic (mMem.mp (sfMem.mp hd).1).1 c,gcd_dvd_right _ _⟩
  rw [piece_sf,← sum_fiberwise_of_maps_to hg]
  let T := fun g => ∑ d ∈ sfM D with overlap d c = g, |piece N Z c h d|
  have hh (g : R) (_ : g ∈ divs c) : 3^(500*k)*T g ≤ (3:ℝ)^(size N) := by
    let j := D-g.natDegree
    have h₁ : j ≤ D := Nat.sub_le ..
    have hu : Zone n k b s (N/3) j (j/2+100*s) := ⟨f.toScales,by omega,by omega,rfl⟩
    exact (mul_le_mul_of_nonneg_left (fixed_overlap t hc g N D)
      (by positivity)).trans (reduced_estimate f hu t hc hl hn)
  have h₀ := sum_le_card_nsmul _ _ _ hh
  rw [← mul_sum,nsmul_eq_mul] at h₀
  have ht : ((divs c).card:ℝ) ≤ 3^(100*k) :=
    (real_pow (f.small.div c hc.ne_zero (by omega))).trans (rPow (by omega))
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 3^(100*k))).mp
  rw [← mul_assoc,← pow_add,show 100*k+400*k = 500*k by omega]
  exact h₀.trans (mul_le_mul_of_nonneg_right ht (by positivity))

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Long-content tail and the sum over all possible contents.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s N D j : ℕ} {Z c d h : R} {z : Pt}

def mass (n D : ℕ) (Z h c : R) :=
  ∑ d ∈ M D, |piece (n-3*c.natDegree) Z c h d|

theorem mass_nonneg (n D : ℕ) (Z h c : R) : 0 ≤ mass n D Z h c :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem mass_triv (a : Small n k) (t : Curved n Z h)
    (hc : c ∈ smallM (n/3)) (D : ℕ) :
    mass n D Z h c ≤ (3:ℝ)^(k+size (n-3*c.natDegree)) := by
  let N := n-3*c.natDegree
  obtain ⟨hm,hl⟩ := small_mem.mp hc
  have hd : 3*c.natDegree ≤ n := by omega
  have he (z : Pt) (hz : z ∈ box N) : source Z c h z ∈ M n :=
    t.back _ (peel_monic (mMem.mpr ⟨hm,rfl⟩) ((G_box (ok_sub t.okn hd)).mpr hz) hd)
  have hh (z : Pt) (hz : z ∈ box N) :
      ((M D).filter (fun d => d ∣ source Z c h z)).card ≤ 3^k := by
    obtain ⟨hx,hx'⟩ := mMem.mp (he z hz)
    exact (card_le_card (fun d h => (div_mem hx.ne_zero).mpr
      ⟨(mMem.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)).trans
        (a.div _ hx.ne_zero (by omega))
  have h₁ : (∑ d ∈ M D, ((box N).filter (fun z => d ∣ source Z c h z)).card) =
      ∑ z ∈ box N, ((M D).filter (fun d => d ∣ source Z c h z)).card := by
    simp only [count_eq]
    rw [sum_comm]
  have h₂ := sum_le_card_nsmul _ _ _ hh
  rw [← h₁,smul_eq_mul,box_card,mul_comm,← pow_add] at h₂
  have h₃ : (∑ d ∈ M D, (((box N).filter (fun z => d ∣ source Z c h z)).card:ℝ)) ≤
      (3:ℝ)^(k+size N) := by exact_mod_cast h₂
  exact (sum_le_sum (fun _ _ => abs_sum_card _ _ (fun _ _ => pair_le Z c h _))).trans h₃

theorem mass_scaled (a : Funds n k b s) (t : Curved n Z h)
    (hD : 3*D+200000000*s ≤ 2*(n/3)) (hc : c ∈ smallM (n/3)) :
    (3:ℝ)^(50*k+c.natDegree)*mass n D Z h c ≤ 3^(size n) := by
  obtain ⟨hm,hl⟩ := small_mem.mp hc
  have h₀ : 3*c.natDegree ≤ n := by omega
  have he := size_sub h₀
  by_cases hs : c.natDegree ≤ 100*k
  · have h₁ := piece_short a t hD hm hs (Nat.sub_add_cancel h₀)
    refine (mul_le_mul_of_nonneg_right (rPow (by omega : 50*k+c.natDegree ≤ 400*k))
      (mass_nonneg ..)).trans (h₁.trans (rPow (by omega)))
  refine (mul_le_mul_of_nonneg_left (mass_triv a.small t hc D) (by positivity)).trans ?_
  rw [← pow_add]
  exact rPow (by omega)

theorem mass_degree (a : Funds n k b s) (t : Curved n Z h)
    (hD : 3*D+200000000*s ≤ 2*(n/3)) (j : ℕ) :
    3^(50*k)*(∑ c ∈ smallM (n/3) with c.natDegree = j, mass n D Z h c) ≤ (3:ℝ)^(size n) := by
  let S := (smallM (n/3)).filter fun c => c.natDegree = j
  have hs : S.card ≤ 3^j := by
    rw [← mCard j]
    exact card_le_card (fun _ h => mMem.mpr
      ⟨(small_mem.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  have hh (c : R) (hc : c ∈ S) : 3^(50*k+j)*mass n D Z h c ≤ (3:ℝ)^(size n) := by
    rw [← (mem_filter.mp hc).2]
    exact mass_scaled a t hD (mem_filter.mp hc).1
  have he := sum_le_card_nsmul _ _ _ hh
  rw [← mul_sum,nsmul_eq_mul,pow_add,mul_comm _ ((3:ℝ)^j),mul_assoc] at he
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 3^j)).mp
    (he.trans (mul_le_mul_of_nonneg_right (real_pow hs) (by positivity)))

theorem mass_all (a : Funds n k b s) (t : Curved n Z h)
    (hD : 3*D+200000000*s ≤ 2*(n/3)) :
    3^(40*k)*(∑ c ∈ smallM (n/3), mass n D Z h c) ≤ (3:ℝ)^(size n) := by
  have hd (c : R) (hc : c ∈ smallM (n/3)) : c.natDegree ∈ range (n+1) :=
    mem_range.mpr (by have := (small_mem.mp hc).2; omega)
  have he := sum_le_card_nsmul (range (n+1)) _ _ (fun j _ => mass_degree a t hD j)
  rw [← mul_sum,nsmul_eq_mul,card_range,sum_fiberwise_of_maps_to hd] at he
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 3^(10*k))).mp
  rw [← mul_assoc,← pow_add,show 10*k+40*k = 50*k by omega]
  exact he.trans (mul_le_mul_of_nonneg_right
    ((real_pow a.small.poly).trans (rPow (by omega))) (by positivity))

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Cube-content parametrization of the translated slice. No coprimality
between the content and the shift is imposed.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s D : ℕ} {Z c d h P : R} {u : Code}

def slice (n : ℕ) (Z h : R) := (M n).filter fun P => slots (Z*P+h)

def allCodes (n : ℕ) : Finset Code := (smallM (n/3)).sigma (remainders n)

theorem all_mem : u ∈ allCodes n ↔ (u.1.Monic ∧ u.1.natDegree ≤ n/3) ∧
    u.2 ∈ flat (n-3*u.1.natDegree) ∧ Squarefree u.2 := by
  rw [allCodes,mem_sigma,small_mem,remainders,mem_filter]

theorem Curved.decode_mem (t : Curved n Z h) (hu : u ∈ allCodes n) :
    decode Z h u ∈ slice n Z h := by
  obtain ⟨⟨hm,hd⟩,hf,_⟩ := all_mem.mp hu
  have hg := fMem.mp (peel_flat t.okn (mMem.mpr ⟨hm,rfl⟩) hf (by omega))
  rw [slice,mem_filter,decode,revertP,t.rev]
  exact ⟨t.back _ hg.1,hg.2⟩

theorem Curved.decode_inj (t : Curved n Z h) : Set.InjOn (decode Z h) (allCodes n : Set Code) := by
  intro u hu v hv he
  obtain ⟨⟨h₁,hd⟩,hf,hs⟩ := all_mem.mp hu
  obtain ⟨⟨h₂,_⟩,hf',hs'⟩ := all_mem.mp hv
  have hh : u.1^3*u.2 = v.1^3*v.2 := sub_left_inj.mp (mul_left_cancel₀ t.zn he)
  obtain ⟨p,hp⟩ := exists_G (fMem.mp (peel_flat t.okn (mMem.mpr ⟨h₁,rfl⟩)
    hf (by omega))).2
  have hp' : p ≠ 0 := by
    intro hz
    rw [hz,G_zero] at hp
    exact mul_ne_zero (pow_ne_zero 3 h₁.ne_zero) (mMem.mp (fMem.mp hf).1).1.ne_zero hp.symm
  have hc := (cube_unique hp' h₁ (fMem.mp hf).2 hs hp.symm).trans
    (cube_unique hp' h₂ (fMem.mp hf').2 hs' (hh.symm.trans hp.symm)).symm
  rw [hc] at hh
  exact Sigma.ext hc (heq_of_eq (mul_left_cancel₀ (pow_ne_zero 3 h₂.ne_zero) hh))

theorem Curved.encode (t : Curved n Z h) (hp : P ∈ slice n Z h) :
    ∃ u ∈ allCodes n, decode Z h u = P := by
  obtain ⟨hp,hf⟩ := mem_filter.mp hp
  have hm := t.direct _ hp
  obtain ⟨p,he⟩ := exists_G hf
  rw [← he] at hm
  obtain ⟨hm,hd⟩ := mMem.mp hm
  have hpn : p ≠ 0 := by intro h; rw [h,G_zero] at hm; exact hm.ne_zero rfl
  let c := common p
  let F := G (part c p)
  have hc : c.Monic := common_mon hpn
  have heq : c^3*F = G p := part_G hc.ne_zero (dvd_refl _)
  have hm' : F.Monic := part_monic hm hc (dvd_refl _)
  have hs : Squarefree F :=
    (G_sf _).mpr (isCoprime_div_gcd_div_gcd_of_gcd_ne_zero (common_ne hpn))
  have hd' : 3*c.natDegree+F.natDegree = n := by
    rw [← natDegree_pow,← (hc.pow 3).natDegree_mul hm',heq,hd]
  refine ⟨⟨c,F⟩,all_mem.mpr ⟨⟨hc,show c.natDegree ≤ n/3 by omega⟩,
    fMem.mpr ⟨mMem.mpr ⟨hm',show F.natDegree = n-3*c.natDegree by omega⟩,G_flat _⟩,hs⟩,?_⟩
  change Z*(c^3*F-h) = P
  rw [heq,he,t.fwd]

theorem pieces (ho : ok n) (hc : c ∈ smallM (n/3)) (Z h d : R) :
    (∑ F ∈ remainders n c with d ∣ revertP Z h c F, mu (revertP Z h c F)*mu F) =
      piece (n-3*c.natDegree) Z c h d := by
  have hn : 3*c.natDegree ≤ n := by have := (small_mem.mp hc).2; omega
  rw [remainders,filter_filter,sum_filter,flat_eq (ok_sub ho hn),sum_image G_inj.injOn,piece,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  change (if Squarefree (G z) ∧ d ∣ source Z c h z then pairTerm Z c h z else 0) =
    if d ∣ source Z c h z then pairTerm Z c h z else 0
  by_cases hs : Squarefree (G z)
  · simp [hs]
  · simp [hs,pairTerm,mu_sf]

def sliceLine (n : ℕ) (Z h d : R) (isLam : Bool) :=
  ∑ P ∈ slice n Z h with d ∣ P, mu P * FlatThree.wt isLam (Z*P+h)

theorem sliceLine_eq (t : Curved n Z h) (d : R) (isLam : Bool) :
    sliceLine n Z h d isLam = ∑ c ∈ smallM (n/3), SliceShift.coeff isLam c *
      piece (n-3*c.natDegree) Z c h d := by
  let f (u : Code) := SliceShift.coeff isLam u.1 * (mu (decode Z h u)*mu u.2)
  have he : ∑ u ∈ allCodes n with d ∣ decode Z h u, f u = sliceLine n Z h d isLam := by
    refine sum_bij (fun u _ => decode Z h u) ?_ ?_ ?_ ?_
    · exact fun _ hu => mem_filter.mpr ⟨t.decode_mem (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
    · exact fun _ hu _ hv => t.decode_inj (mem_filter.mp hu).1 (mem_filter.mp hv).1
    · intro P hp
      obtain ⟨u,hu,he⟩ := t.encode (mem_filter.mp hp).1
      exact ⟨u,mem_filter.mpr ⟨hu,by rw [he]; exact (mem_filter.mp hp).2⟩,he⟩
    · intro u hu
      obtain ⟨⟨hc,_⟩,hf,hs⟩ := all_mem.mp (mem_filter.mp hu).1
      unfold f
      rw [decode,revertP,t.rev,cube_weight isLam hc (mMem.mp (fMem.mp hf).1).1 hs]
      ring
  rw [← he,allCodes,filter_sigma,sum_sigma]
  refine sum_congr rfl fun c hc => ?_
  rw [← pieces t.okn hc,mul_sum]
  rfl

def sliceTotal (n D : ℕ) (Z h : R) (isLam : Bool) :=
  ∑ d ∈ M D, |sliceLine n Z h d isLam|

theorem slice_le (t : Curved n Z h) (D : ℕ) (isLam : Bool) :
    sliceTotal n D Z h isLam ≤ ∑ c ∈ smallM (n/3), mass n D Z h c := by
  unfold mass
  rw [sum_comm]
  refine sum_le_sum fun d hd => ?_
  rw [sliceLine_eq t]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (SliceShift.coeff_le isLam (small_mem.mp hc).1)

theorem slice_bound (a : Funds n k b s) (t : Curved n Z h)
    (hD : 3*D+200000000*s ≤ 2*(n/3)) (isLam : Bool) :
    3^(40*k)*sliceTotal n D Z h isLam ≤ (3:ℝ)^(size n) :=
  (mul_le_mul_of_nonneg_left (slice_le t D isLam) (by positivity)).trans (mass_all a t hD)

end GenThree
end
end

section
/-
SPDX-License-Identifier: Apache-2.0
Choosing all the scales at fixed positive density.
-/

open Polynomial Finset FlatThree SliceShift EEJ
open scoped Classical
noncomputable section
namespace GenThree

variable {n k b s D A W : ℕ} {ε : ℝ}

def factorScale (b : ℕ) := 100000000*(b*(b*2^b))

theorem funds_fixed (b W : ℕ) (hw : 0 < W) :
    ∃ K : ℕ, ∀ n k : ℕ, K ≤ k → 0 < n → n < W*(k+1) →
      ∀ s, 1000000000*s ≤ n → n ≤ b*s → factorScale b*k ≤ s → Funds n k b s := by
  let r := 20*W+b*2^b+(2*b)*(2^b*2^b)+2^(2*b)
  have hpow : 0 < (2:ℕ)^(2*b) := by positivity
  have hr : 1 ≤ r := by unfold r; omega
  obtain ⟨K,hK⟩ := fixed_params r hr
  refine ⟨K,fun n k hk hn hu s h₁ h₂ h₃ => ?_⟩
  have h₄ : 20*n < r*r*(k+1) := by
    have hh : 20*W ≤ r*r := (show 20*W ≤ r by unfold r; omega).trans (Nat.le_mul_of_pos_left _ hr)
    exact (Nat.mul_lt_mul_of_pos_left hu (by decide : 0 < 20)).trans_le
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hh)
  have h₅ := (hK (20*n) k hk (by omega) h₄).1
  have hs := h₅.small.shrink hn (by omega)
  have hi := h₅.indices
  unfold factorScale at h₃
  simp only [mul_assoc] at h₃
  refine ⟨⟨hs,h₁,h₂,h₃⟩,?_,?_,?_⟩
  · exact le_trans (by unfold r; omega) hi
  · exact le_trans (by unfold r; omega) hi
  intro Q hq hd
  refine le_trans ?_ (h₅.distinct Q hq hd)
  unfold cost
  have hm : b*2^b ≤ r := by unfold r; omega
  gcongr

theorem funds_choice (A : ℕ) (hA : 1000000000 ≤ A) :
    ∃ (ν : ℝ) (n₀ : ℕ), 0 < ν ∧ ∀ n ≥ n₀,
      ∃ k s, Funds n k (2*A) s ∧ ν*n ≤ k ∧ A*s ≤ n := by
  let b := 2*A
  let W := A*factorScale b
  have ha : 0 < A := by omega
  have hb : 0 < b := by unfold b; omega
  have hf : 0 < factorScale b := by unfold factorScale; positivity
  have hw : 0 < W := Nat.mul_pos ha hf
  obtain ⟨K,hK⟩ := funds_fixed b W hw
  refine ⟨(1/(W:ℝ))/2,(K+1)*W,by positivity,?_⟩
  intro n hn
  let k := n/W
  let s := n/A
  have hk : K+1 ≤ k := (Nat.le_div_iff_mul_le hw).mpr hn
  have hk' : W*k ≤ n := Nat.mul_div_le _ _
  have ht : factorScale b*k ≤ s := (Nat.le_div_iff_mul_le ha).mpr
    (by rw [mul_comm _ A,← mul_assoc]; exact hk')
  have hs : 0 < s := (Nat.mul_pos hf (by omega : 0 < k)).trans_le ht
  have hl : A*s ≤ n := Nat.mul_div_le _ _
  have hu : n ≤ b*s := by
    have h : n < A*(s+1) := Nat.lt_mul_div_succ n ha
    unfold b
    rw [show 2*A*s = A*(s+s) by ring]
    exact h.le.trans (Nat.mul_le_mul_left _ (by omega))
  have he : n < W*(k+1) := Nat.lt_mul_div_succ n hw
  have hp : 0 < n := (Nat.mul_pos ha hs).trans_le hl
  refine ⟨k,s,hK _ _ (by omega) hp he _ ((Nat.mul_le_mul_right _ hA).trans hl)
    hu ht,?_,hl⟩
  linarith [rate_eps hw (by omega : 1 ≤ k) he]

theorem gap_size (he : 0 < ε) (ha : (1000000000:ℝ) ≤ A*ε)
    (hn : 8 ≤ n) (hs : A*s ≤ n)
    (hd : (D:ℝ) ≤ (2/3-ε)*((n/3:ℕ):ℝ)) :
    3*D+200000000*s ≤ 2*(n/3) := by
  have h₀ : (A:ℝ)*s ≤ 4*((n/3:ℕ):ℝ) := by exact_mod_cast (by omega : A*s ≤ 4*(n/3))
  have h₁ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) s)
  have h₂ := mul_le_mul_of_nonneg_right h₀ he.le
  have ht : 3*(D:ℝ)+200000000*s ≤ 2*((n/3:ℕ):ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) s]
  exact_mod_cast ht

theorem nonflat (ε : ℝ) (isLam : Bool) (he : 0 < ε) (_ : ε ≤ 1/10) :
    ∃ (c C₀ : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < C₀ ∧ ∀ (n D : ℕ) (e : ZMod 3) (h : R),
      n₀ ≤ n → ok n → e ≠ 0 → valid n e h →
      (∃ i : ℕ, i % 3 = 2 ∧ h.coeff i ≠ 0) →
      (D:ℝ) ≤ (2/3-ε)*((n/3:ℕ):ℝ) →
      sliceTotal n D (C e) h isLam ≤ C₀*(3:ℝ)^((size n:ℝ)-c*n) := by
  obtain ⟨A,hA⟩ := exists_nat_gt (max 1000000000 (1000000000/ε))
  have ha : 1000000000 ≤ A := by exact_mod_cast (le_max_left _ _).trans hA.le
  have hb := (div_le_iff₀ he).mp ((le_max_right _ _).trans hA.le)
  obtain ⟨ν,n₀,hν,hN⟩ := funds_choice A ha
  refine ⟨ν,1,n₀+8,hν,one_pos,?_⟩
  intro n D e h hn ho hz hh hf hd
  obtain ⟨k,s,a,hk,hs⟩ := hN n (by omega)
  have h₁ := gap_size he hb (by omega : 8 ≤ n) hs hd
  have h₂ := slice_bound a (curved ho hz hh (second_ne hf)) h₁ isLam
  have h₃ : 40*k ≤ size n := by
    have := size_low n
    have := a.sk
    omega
  have h₄ : 0 ≤ sliceTotal n D (C e) h isLam := sum_nonneg fun _ _ => abs_nonneg _
  rw [one_mul]
  exact (le_abs_self _).trans ((abs_scaled (by rwa [abs_of_nonneg h₄] :
    3^(40*k)*|sliceTotal n D (C e) h isLam| ≤ (3:ℝ)^(size n))).trans
    (rate_power hk (by omega) h₃))

end GenThree
end
end
