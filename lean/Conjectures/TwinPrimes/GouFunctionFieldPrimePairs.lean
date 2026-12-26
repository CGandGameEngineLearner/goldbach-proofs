import Conjectures.Goldbach.GouFunctionFieldGoldbach

section
open Polynomial PolynomialGoldbach
open scoped BigOperators Classical

namespace GouTwin

noncomputable section

def twinFullError (F : Type) [Field F] [Fintype F]
    (n : ℕ) (h : Polynomial F) : ℝ :=
  |(∑ f ∈ monics F n, weight f * weight (f+h)) -
    (Fintype.card F : ℝ)^n * ∏' p : Polynomial F, localFactor h p|

theorem twin_small_bound (F : Type) [Field F] [Fintype F] :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : Polynomial F),
      1 ≤ n → n < 91 → h ≠ 0 → h.natDegree < n →
      twinFullError F n h ≤ C * (Fintype.card F : ℝ)^((23:ℝ)*n/24) := by
  classical
  let box := (Finset.Icc (1 : ℕ) 90) ×ˢ polyDegLt F 91
  let T : ℝ := ∑ z ∈ box, twinFullError F z.1 z.2
  have hT : 0 ≤ T := by
    apply Finset.sum_nonneg
    intro z hz
    exact abs_nonneg _
  refine ⟨1+T, by linarith, ?_⟩
  intro n h hn hn91 hh hd
  have hp : (n,h) ∈ box := by
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hn, by omega⟩, ?_⟩
    apply (mem_polyDegLt h).2
    rw [Polynomial.degree_eq_natDegree hh]
    exact_mod_cast (show h.natDegree < 91 by omega)
  have ht : twinFullError F n h ≤ T := by
    apply Finset.single_le_sum (f := fun z => twinFullError F z.1 z.2)
      (fun z hz => abs_nonneg _) hp
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hpow : 1 ≤ (Fintype.card F : ℝ)^((23:ℝ)*n/24) :=
    Real.one_le_rpow hq1 (by positivity)
  calc
    twinFullError F n h ≤ 1+T := by linarith
    _ = (1+T)*1 := by ring
    _ ≤ (1+T)*(Fintype.card F : ℝ)^((23:ℝ)*n/24) :=
      mul_le_mul_of_nonneg_left hpow (by linarith)

def TwinLargeBound : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
    Odd (Fintype.card F) → 10^200 < Fintype.card F →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 91 ≤ n → ∀ h : Polynomial F,
      h ≠ 0 → h.natDegree < n →
      twinFullError F n h ≤ C * (Fintype.card F : ℝ)^((23:ℝ)*n/24)

def TwinTarget : Prop := by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
    let q := Fintype.card F
    Odd q → 10^200 < q →
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → F)).image (fun a =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.monomial i.1 (a i))
    let L := fun f : Polynomial F =>
      if h : ∃ (p : Polynomial F) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f=p^k then
        ((Classical.choose h).natDegree : ℝ) else 0
    let S := fun D : Polynomial F => ∏' p : Polynomial F, if p.Monic ∧ Irreducible p then
      if p ∣ D then (1 - 1 / (q : ℝ) ^ p.natDegree)⁻¹
      else 1 - 1 / ((q : ℝ) ^ p.natDegree - 1)^2 else 1
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : Polynomial F, h ≠ 0 → h.natDegree < n →
      |(∑ f ∈ M n, L f * L (f+h)) - (q:ℝ)^n * S h| ≤ C * (q:ℝ)^((23:ℝ)*n/24)

theorem twinTarget_of_large (hlarge : TwinLargeBound) : TwinTarget := by
  classical
  intro F _ _ q ho hq
  obtain ⟨Cs, hCs, hs⟩ := twin_small_bound F
  obtain ⟨Cl, hCl, hl⟩ := hlarge F ho hq
  refine ⟨Cs+Cl, by linarith, ?_⟩
  intro n hn h hh hdeg
  change twinFullError F n h ≤ (Cs+Cl)*(q:ℝ)^((23:ℝ)*n/24)
  by_cases hn91 : 91 ≤ n
  · exact (hl n hn91 h hh hdeg).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (hs n h hn (by omega) hh hdeg).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end

end GouTwin
end

section
open Polynomial PolynomialGoldbach PolynomialGoldbach.Balance AstraPellet
open scoped Classical

namespace GouTwin
noncomputable section

theorem twin_coprime_neg_right_iff {R : Type*} [CommRing R] (a b : R) :
    IsCoprime a (-b) ↔ IsCoprime a b := by
  constructor <;> rintro ⟨u,v,h⟩
  · exact ⟨u,-v,by simpa using h⟩
  · exact ⟨u,-v,by simpa using h⟩

def TwinFineLongLarge : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ (n j k : ℕ), 91 ≤ n → 39*n/50+1 ≤ j → j ≤ n → k ≤ n/2 →
  ∀ (N B Q b₁ b₂ : F[X]), N ≠ 0 → N.natDegree < n →
    B ∈ monics F (n-j) → Q ∈ monics F k →
    b₁ ∈ monics F j → b₂ ∈ monics F (n-k) →
    IsCoprime Q b₁ → IsCoprime Q B → IsCoprime (Q*B) N →
    Q*b₂-B*b₁ = -N →
    let L := j-k
    (|∑ w ∈ polyDegLt F L,
      if IsCoprime (Q*w+b₁) N then polyMu (Q*w+b₁) else 0| ≤
        (q : ℝ)^((L:ℝ)-11*(n:ℝ)/250+4)) ∧
    |∑ w ∈ polyDegLt F L,
      if IsCoprime (Q*w+b₁) N ∧ IsCoprime (B*w+b₂) N then
        polyMu (Q*w+b₁) * polyMu (B*w+b₂) else 0| ≤
        (q : ℝ)^((L:ℝ)-11*(n:ℝ)/250+4)

set_option maxHeartbeats 2000000 in
theorem twin_long_exp {q n j k r s β e : ℕ}
    (hq : 10^200 < q) (hn : 91 ≤ n)
    (hj : 39*n/50+1 ≤ j) (hk : k ≤ n/2)
    (hr : r ≤ n+1+(j-k)) (he : e ≤ n+1)
    (hb : β ≤ (1+6*5^((j-k)+2*(2*r-s+e)))*2) :
    (β:ℝ)*(q:ℝ)^(((j-k:ℕ):ℝ)-(((j-k)/2-5:ℕ):ℝ)/2) ≤
        (q:ℝ)^(((j-k:ℕ):ℝ)-11*(n:ℝ)/250+4) := by
  have heq : j+1-k-1 = j-k := by omega
  have hβ : β ≤ (1+6*5^((j+1-k-1)+2*(2*r-s+(n+1))))*2 := by
    rw [heq]
    exact hb.trans (by gcongr)
  have hh := long_exp (q:=q) (d:=n+1) (j:=j+1) (k:=k) (r:=r) (s:=s) (β:=β)
    hq (by omega) (by omega) (by omega) (by omega) hβ
  dsimp only at hh
  rw [heq] at hh
  refine hh.trans (Real.rpow_le_rpow_of_exponent_le ?_ ?_)
  · exact_mod_cast (show 1 ≤ q by omega)
  · push_cast
    linarith

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4096 in
theorem twinFineLongLarge : TwinFineLongLarge := by
  intro F _ _ q ho hq n j k hn hj hj' hk N B Q b₁ b₂ hN hNdeg hB hQ hb₁ hb₂ hc _ hcop hdet L
  let D := -N
  have hD : D ≠ 0 := neg_ne_zero.mpr hN
  have hDdeg : D.natDegree ≤ n+1 := by dsimp [D]; rw [natDegree_neg]; omega
  have hcopD : IsCoprime (Q*B) D := (twin_coprime_neg_right_iff _ _).mpr hcop
  have ne : (2:F) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two_of_odd_card ho)
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨mQ,eQ⟩ := (mem_monics _ _).mp hQ
  obtain ⟨mB,eB⟩ := (mem_monics _ _).mp hB
  obtain ⟨m₁,e₁⟩ := (mem_monics _ _).mp hb₁
  obtain ⟨m₂,e₂⟩ := (mem_monics _ _).mp hb₂
  have hL : 8 ≤ L := by dsimp [L]; omega
  have e₁' : Q.natDegree + L ≤ b₁.natDegree := by dsimp [L]; omega
  have e₂' : B.natDegree + L ≤ b₂.natDegree := by dsimp [L]; omega
  have hc₂ : IsCoprime B b₂ := by
    obtain ⟨u,v,hu⟩ := hcopD.of_mul_left_right
    exact ⟨u-v*b₁,v*Q,by linear_combination hu + v * hdet⟩
  constructor
  · have hb : ∀ i, (![b₁] : Fin 1 → F[X]) i ≠ 0 := by simp [m₁.ne_zero]
    have hdeg : ∀ i, (![Q] : Fin 1 → F[X]) i = 0 ∨ (![Q] i).natDegree + L ≤ (![b₁] i).natDegree := by simp [e₁']
    have hm : ∀ i, ((![b₁] : Fin 1 → F[X]) i).Monic := by simp [m₁]
    have ha : ∀ i, (![Q] : Fin 1 → F[X]) i ≠ 0 := by simp [mQ.ne_zero]
    have hcc : ∀ i, IsCoprime ((![Q] : Fin 1 → F[X]) i) (![b₁] i) := by simp [hc]
    have hdd : ∀ t : Fin 1, t ≠ ⟨0,by decide⟩ → (![Q] 0)*(![b₁] t)-(![Q] t)*(![b₁] 0)=D := by
      intro t ht
      exact (ht (Subsingleton.elim _ _)).elim
    have hr : (∑ t : Fin 1, (![b₁] t).natDegree) = j := by simp [e₁]
    obtain ⟨β,hβ,hw⟩ := AstraG12.packetMinimal L j ![Q] ![b₁] D (by decide) hb hdeg hD ho hL ha hcc hdd hr
      (AstraG12.traceAndWeightsNative L j ![Q] ![b₁] D (by decide) hb hdeg hD ι ne ho hL ha hcc hdd hr)
    have hit := onePoint L j D hD ![Q] ![b₁] hb hdeg ho
    rw [ite_eq_left hm] at hit
    change (∑ w ∈ polyDegLt F L, if IsCoprime (Q*w+b₁) D then polyMu (Q*w+b₁) else 0) = _ at hit
    dsimp [D] at hit
    simp only [twin_coprime_neg_right_iff] at hit
    rw [hit,abs_mul,sign_abs,one_mul]
    exact hw.trans (twin_long_exp (s:=1) hq hn hj hk (by omega) hDdeg hβ)
  · have hb : ∀ i, (![b₁,b₂] : Fin 2 → F[X]) i ≠ 0 := by simp [Fin.forall_fin_two,m₁.ne_zero,m₂.ne_zero]
    have hdeg : ∀ i, (![Q,B] : Fin 2 → F[X]) i = 0 ∨ (![Q,B] i).natDegree + L ≤ (![b₁,b₂] i).natDegree :=
      by simp only [Fin.forall_fin_two]; exact ⟨Or.inr e₁',Or.inr e₂'⟩
    have hm : ∀ i, ((![b₁,b₂] : Fin 2 → F[X]) i).Monic := by simp [Fin.forall_fin_two,m₁,m₂]
    have ha : ∀ i, (![Q,B] : Fin 2 → F[X]) i ≠ 0 := by simp [Fin.forall_fin_two,mQ.ne_zero,mB.ne_zero]
    have hcc : ∀ i, IsCoprime ((![Q,B] : Fin 2 → F[X]) i) (![b₁,b₂] i) := by simp [Fin.forall_fin_two,hc,hc₂]
    have hdd : ∀ t : Fin 2, t ≠ ⟨0,by decide⟩ → (![Q,B] 0)*(![b₁,b₂] t)-(![Q,B] t)*(![b₁,b₂] 0)=D := by
      rw [Fin.forall_fin_two]
      exact ⟨fun he => (he rfl).elim, fun _ => hdet⟩
    have hr : (∑ t : Fin 2, (![b₁,b₂] t).natDegree) = n+L := by
      rw [Fin.sum_univ_two]; change b₁.natDegree + b₂.natDegree = n+L; dsimp [L]; omega
    obtain ⟨β,hβ,hw⟩ := AstraG12.packetMinimal L (n+L) ![Q,B] ![b₁,b₂] D (by decide) hb hdeg hD ho hL ha hcc hdd hr
      (AstraG12.traceAndWeightsNative L (n+L) ![Q,B] ![b₁,b₂] D (by decide) hb hdeg hD ι ne ho hL ha hcc hdd hr)
    have hit := twoPoint L (n+L) D hD ![Q,B] ![b₁,b₂] hb hdeg ho hdet hcopD
    rw [ite_eq_left hm] at hit
    change (∑ w ∈ polyDegLt F L, if IsCoprime (Q*w+b₁) D ∧ IsCoprime (B*w+b₂) D then polyMu (Q*w+b₁) * polyMu (B*w+b₂) else 0) = _ at hit
    dsimp [D] at hit
    simp only [twin_coprime_neg_right_iff] at hit
    rw [hit,abs_mul,sign_abs,one_mul]
    exact hw.trans (twin_long_exp (s:=2) hq hn hj hk (by omega) hDdeg hβ)

end
end GouTwin
end

section
open Polynomial
open PolynomialGoldbach
open PolynomialGoldbach.Balance
open AstraSOfficialFineShort
open scoped Classical
namespace GouTwin
noncomputable section
variable {F : Type} [Field F] [Fintype F]

def twinCoprimeSum (N : Polynomial F) (d : ℕ) : ℝ :=
  ∑ f ∈ (monics F d).filter (fun f => IsCoprime f N), weight f * weight (f + N)

set_option maxHeartbeats 3000000 in
theorem twin_coprime_eq_divisor_sum {d : ℕ} (hd : 1 ≤ d) {N : Polynomial F}
    (hN : N.natDegree < d) :
    twinCoprimeSum N d =
      - ∑ j ∈ Finset.Icc 1 d, (j : ℝ) *
          ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ∑ f ∈ (monics F d).filter (fun f => C ∣ f + N ∧ IsCoprime f N),
              weight f := by
  have hexpand : twinCoprimeSum N d =
      - ∑ f ∈ (monics F d).filter (fun f => IsCoprime f N),
          ∑ C ∈ ((Finset.Icc 1 d).biUnion (fun j => (monics F j).filter (fun C => IsCoprime C N))),
            if C ∣ f + N then (C.natDegree : ℝ) * polyMu C * weight f else 0 := by
    unfold twinCoprimeSum
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro f hf
    obtain ⟨hfm, hfcop⟩ := Finset.mem_filter.mp hf
    obtain ⟨hfmon, hfdeg⟩ := (mem_monics f d).mp hfm
    have hlt : N.natDegree < f.natDegree := by omega
    have hgm : (f + N).Monic := hfmon.add_of_left (degree_lt_degree hlt)
    have hgd : (f + N).natDegree = d := (natDegree_add_eq_left_of_natDegree_lt hlt).trans hfdeg
    rw [weight_eq_neg_sum_polyMu_mul_natDegree hgm (by omega), mul_neg, Finset.mul_sum]
    congr 1
    let U := (Finset.Icc 1 d).biUnion (fun j => (monics F j).filter (fun C => IsCoprime C N))
    rw [← Finset.sum_filter]
    have hset : (monicDivisors (f + N)).filter (fun C => 1 ≤ C.natDegree) = U.filter (· ∣ f + N) := by
      ext C
      simp only [Finset.mem_filter, mem_monicDivisors hgm.ne_zero, U, Finset.mem_biUnion,
        Finset.mem_Icc, mem_monics]
      constructor
      · rintro ⟨⟨hCm, hCd⟩, hC1⟩
        have hCle : C.natDegree ≤ d := hgd ▸ natDegree_le_of_dvd hCd hgm.ne_zero
        have hCcop : IsCoprime C N := by
          obtain ⟨u, v, huv⟩ := hfcop
          obtain ⟨q, hq⟩ := hCd
          exact ⟨u * q, v - u, by linear_combination huv - u * hq⟩
        exact ⟨⟨C.natDegree, ⟨hC1, hCle⟩, ⟨hCm, rfl⟩, hCcop⟩, hCd⟩
      · rintro ⟨⟨j, ⟨hj1, _⟩, ⟨hCm, hCj⟩, _⟩, hCd⟩
        exact ⟨⟨hCm, hCd⟩, by omega⟩
    have hdrop : ∑ C ∈ monicDivisors (f + N), weight f * (polyMu C * (C.natDegree : ℝ)) =
        ∑ C ∈ (monicDivisors (f + N)).filter (fun C => 1 ≤ C.natDegree),
          weight f * (polyMu C * (C.natDegree : ℝ)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro C hC hnot
      have h0 : C.natDegree = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hC, by omega⟩)
      simp [h0]
    rw [hdrop, hset]
    apply Finset.sum_congr rfl
    intro C _
    ring
  rw [hexpand, Finset.sum_comm]
  congr 1
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C hC
    have hCj : C.natDegree = j := ((mem_monics C j).mp (Finset.mem_filter.mp hC).1).2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : ((monics F d).filter (fun f => IsCoprime f N)).filter (fun f => C ∣ f + N) =
        (monics F d).filter (fun f => C ∣ f + N ∧ IsCoprime f N) := by
      ext f; simp only [Finset.mem_filter]; tauto
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro f _
    rw [hCj]; ring
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro C hCi hCj
    have hi := ((mem_monics C i).mp (Finset.mem_filter.mp hCi).1).2
    have hj := ((mem_monics C j).mp (Finset.mem_filter.mp hCj).1).2
    exact hij (hi.symm.trans hj)





set_option maxHeartbeats 3000000 in
theorem twin_noncoprime_residue_weight_le {N : Polynomial F} {n : ℕ}
    (hN : N ≠ 0) (hdeg : N.natDegree ≤ n) (P : Polynomial F → Prop) :
    (∑ f ∈ (monics F n).filter (fun f => P f ∧ ¬IsCoprime f N), weight f) ≤ (n:ℝ)^2 := by
  have hs := (sum_monics_not_coprime_weight_le n hN).2
  have hsubset : (monics F n).filter (fun f => P f ∧ ¬IsCoprime f N) ⊆
      (monics F n).filter (fun f => ¬IsCoprime f N) := by
    intro f hf
    obtain ⟨hm,_,hc⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨hm,hc⟩
  calc
    _ ≤ ∑ f ∈ (monics F n).filter (fun f => ¬IsCoprime f N), weight f :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun f _ _ => weight_nonneg f)
    _ ≤ (N.natDegree:ℝ) := hs
    _ ≤ (n:ℝ) := by exact_mod_cast hdeg
    _ ≤ (n:ℝ)^2 := by
      rcases n with _ | n
      · norm_num
      · push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) n]

omit [Fintype F] in
theorem twin_weight_le_degree (f : Polynomial F) : weight f ≤ f.natDegree := by
  unfold weight
  split_ifs with h
  · obtain ⟨k, _, _, hk, he⟩ := Classical.choose_spec h
    have hdeg := congrArg natDegree he
    rw [natDegree_pow] at hdeg
    exact_mod_cast (show (Classical.choose h).natDegree ≤ f.natDegree by
      calc (Classical.choose h).natDegree = 1 * (Classical.choose h).natDegree := by simp
        _ ≤ k * (Classical.choose h).natDegree := Nat.mul_le_mul_right _ hk
        _ = f.natDegree := hdeg.symm)
  · positivity

theorem twin_noncoprime_error {N : Polynomial F} {n : ℕ}
    (hN : N ≠ 0) (hdeg : N.natDegree < n) :
    |(∑ f ∈ monics F n, weight f * weight (f + N)) - twinCoprimeSum N n| ≤ (n:ℝ)^2 := by
  unfold twinCoprimeSum
  rw [← Finset.sum_filter_add_sum_filter_not (s:=monics F n) (p:=fun f => IsCoprime f N)
    (f:=fun f => weight f * weight (f + N))]
  rw [add_sub_cancel_left]
  rw [abs_of_nonneg (Finset.sum_nonneg (fun f _ => mul_nonneg (weight_nonneg f) (weight_nonneg (f + N))))]
  calc
    _ ≤ ∑ f ∈ (monics F n).filter (fun f => ¬IsCoprime f N), weight f * (n:ℝ) := by
      apply Finset.sum_le_sum
      intro f hf
      have hfdeg := ((mem_monics f n).mp (Finset.mem_filter.mp hf).1).2
      have hfd : (f + N).natDegree = n := (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans hfdeg
      exact mul_le_mul_of_nonneg_left ((twin_weight_le_degree (f + N)).trans (by rw [hfd])) (weight_nonneg f)
    _ = (∑ f ∈ (monics F n).filter (fun f => ¬IsCoprime f N), weight f) * (n:ℝ) := by rw [Finset.sum_mul]
    _ ≤ (N.natDegree:ℝ) * (n:ℝ) := mul_le_mul_of_nonneg_right (sum_monics_not_coprime_weight_le n hN).2 (by positivity)
    _ ≤ (n:ℝ)^2 := by rw [pow_two]; gcongr

def twinShortSum (N : Polynomial F) (n : ℕ) : ℝ :=
  - ∑ j ∈ Finset.Icc 1 (39*n/50), (j : ℝ) *
    ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
      polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N), weight f

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem twin_short_error_of_AP (hAP : OriginalPositiveDegreeAP) :
    ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
      Odd q → 10^200 < q → ∃ B : ℝ, 0 < B ∧
      ∀ (n : ℕ), 91 ≤ n → ∀ (N : Polynomial F), N ≠ 0 → N.natDegree < n →
      |twinShortSum N n - (q:ℝ)^n * ∏' p : Polynomial F, localFactor N p| ≤
        B * (q:ℝ)^((23:ℝ)*n/24) := by
  intro F _ _ q hodd hq
  obtain ⟨C₁,hC₁pos,hAPF⟩ := hAP F hodd hq
  refine ⟨(17+C₁) * (q:ℝ)^((23:ℝ)/24), by positivity, ?_⟩
  intro n hn N hN hNd
  let d := n+1
  let K := 39*n/50
  have hd33 : 33 ≤ d := by omega
  have hK_le : K ≤ d := by dsimp [K,d]; omega
  have hq9 : 9 ≤ Fintype.card F := by omega
  have hqR : (10:ℝ)^200 < (q:ℝ) := by exact_mod_cast hq
  have hq0 : 0 < (q:ℝ) := lt_trans (by positivity) hqR
  have hq1 : 1 ≤ (q:ℝ) := by linarith
  let shortSum : ℝ := twinShortSum N n
  let mainApprox : ℝ := (q : ℝ) ^ n * (- ∑ j ∈ Finset.Icc 1 K, (j : ℝ) * coprimeMuPhiSum N j)
  have hshort_err : |shortSum - mainApprox| ≤ (1 + C₁) * (q : ℝ) ^ ((23 : ℝ) * d / 24) := by
    have hdiff_eq : shortSum - mainApprox =
        - ∑ j ∈ Finset.Icc 1 K, (j : ℝ) *
            ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
              polyMu C *
                ((∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N), weight f) -
                  (q : ℝ) ^ n / polyPhi C) := by
      dsimp [shortSum, twinShortSum, mainApprox, coprimeMuPhiSum, K]
      rw [mul_neg, Finset.mul_sum]
      rw [show -(∑ j ∈ Finset.Icc 1 K, (j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
          polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N), weight f) -
          -(∑ j ∈ Finset.Icc 1 K, (q : ℝ) ^ n * ((j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C / polyPhi C)) =
          -(∑ j ∈ Finset.Icc 1 K, ((j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N), weight f -
            (q : ℝ) ^ n * ((j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
              polyMu C / polyPhi C))) by rw [Finset.sum_sub_distrib]; ring]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [show (q : ℝ) ^ n * ((j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
          polyMu C / polyPhi C) =
          (j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ((q : ℝ) ^ n / polyPhi C) by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro C _; ring]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro C _; ring
    rw [hdiff_eq, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hj_short : ∀ j ∈ Finset.Icc 1 K,
        |(j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
          polyMu C * ((∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N), weight f) -
            (q : ℝ) ^ n / polyPhi C)| ≤
        (1 + C₁) * ((d : ℝ) ^ 3 * (1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250)) := by
      intro j hj
      obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.mp hj
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
      have hC_bound : ∀ C ∈ (monics F j).filter (fun C => IsCoprime C N),
          |polyMu C * ((∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N), weight f) -
            (q : ℝ) ^ n / polyPhi C)| ≤
          (d : ℝ) ^ 2 + C₁ * (d:ℝ)^2 * (q : ℝ) ^ ((239:ℝ)*d/250-j) := by
        intro C hC
        obtain ⟨hCm, hCN⟩ := Finset.mem_filter.mp hC
        by_cases hsq : Squarefree C
        · rw [abs_mul]
          have hmu1 : |polyMu C| ≤ 1 := abs_polyMu_le_one C
          have hres_split : (∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N), weight f) =
              (∑ f ∈ (monics F n).filter (fun f => C ∣ f + N), weight f) -
                ∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ ¬IsCoprime f N), weight f := by
            have h1 : ∑ f ∈ (monics F n).filter (fun f => C ∣ f + N), weight f =
                (∑ f ∈ ((monics F n).filter (fun f => C ∣ f + N)).filter (fun f => IsCoprime f N), weight f) +
                ∑ f ∈ ((monics F n).filter (fun f => C ∣ f + N)).filter (fun f => ¬IsCoprime f N), weight f :=
              (Finset.sum_filter_add_sum_filter_not _ _ _).symm
            have hf1 : ((monics F n).filter (fun f => C ∣ f + N)).filter (fun f => IsCoprime f N) =
                (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N) := by
              ext f; simp only [Finset.mem_filter]; tauto
            have hf2 : ((monics F n).filter (fun f => C ∣ f + N)).filter (fun f => ¬IsCoprime f N) =
                (monics F n).filter (fun f => C ∣ f + N ∧ ¬IsCoprime f N) := by
              ext f; simp only [Finset.mem_filter]; tauto
            rw [hf1, hf2] at h1
            linarith
          have htrim_nn : 0 ≤ ∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ ¬IsCoprime f N), weight f :=
            Finset.sum_nonneg (fun f _ => by unfold weight; split_ifs <;> positivity)
          have htrim0 := twin_noncoprime_residue_weight_le hN (show N.natDegree ≤ n by omega) (fun f => C ∣ f + N)
          have htrim : (∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ ¬IsCoprime f N), weight f) ≤ (d : ℝ)^2 := htrim0.trans (by gcongr; exact_mod_cast (show n ≤ d by omega))
          have hcopNeg : IsCoprime C (-N) := by
            obtain ⟨u,v,huv⟩ := hCN
            exact ⟨u,-v,by linear_combination huv⟩
          have hsaw0 := hAPF n j hj1 (by dsimp [K] at hjK; omega) C (-N) hCm hcopNeg hsq
          have hfilter : (monics F n).filter (fun f => C ∣ -N - f) =
              (monics F n).filter (fun f => C ∣ f + N) := by
            ext f
            simp only [Finset.mem_filter]
            rw [show -N - f = -(f + N) by ring, dvd_neg]
          rw [hfilter] at hsaw0
          have hExp : (((n - j : ℕ) : ℝ) *
              (1 - ((1 : ℝ) / 2 - Real.logb (q : ℝ) (352 * Real.exp 1)))) ≤
              (239 : ℝ) * (d : ℝ) / 250 - (j : ℝ) := by
            simpa [d] using (official_exponent_le_fineShort (q:=Fintype.card F) (d:=d) hq hd33 (by simpa [d,K] using hjK))
          have hsaw : _ ≤ C₁ * (d:ℝ)^2 * (q : ℝ)^((239:ℝ)*d/250-j) := hsaw0.trans <|
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hExp) hC₁pos.le).trans (by
              have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
              calc _ = C₁ * 1 * (q : ℝ)^((239:ℝ)*d/250-j) := by ring
                   _ ≤ _ := by gcongr; nlinarith)
          have herr : |(∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N), weight f) -
              (q : ℝ) ^ n / polyPhi C| ≤
              (d : ℝ) ^ 2 + C₁ * (d:ℝ)^2 * (q : ℝ) ^ ((239:ℝ)*d/250-j) := by
            rw [hres_split]
            have hre : (∑ f ∈ (monics F n).filter (fun f => C ∣ f + N), weight f) -
                (∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ ¬IsCoprime f N), weight f) -
                (q : ℝ) ^ n / polyPhi C =
                ((∑ f ∈ (monics F n).filter (fun f => C ∣ f + N), weight f) - (q : ℝ) ^ n / polyPhi C) -
                (∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ ¬IsCoprime f N), weight f) := by ring
            rw [hre]
            calc |_ - _| ≤ |_| + |_| := abs_sub _ _
              _ = |_| + (∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ ¬IsCoprime f N), weight f) := by
                  rw [abs_of_nonneg htrim_nn]
              _ ≤ C₁ * (d:ℝ)^2 * (q : ℝ) ^ ((239:ℝ)*d/250-j) + (d : ℝ) ^ 2 :=
                  (add_le_add hsaw htrim)
              _ = _ := by ring
          exact (mul_le_mul_of_nonneg_right hmu1 (abs_nonneg _)).trans (by simpa using herr)
        · rw [polyMu_eq_zero_of_not_squarefree hsq, zero_mul, abs_zero]
          positivity
      have hsumC : |∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
          polyMu C * ((∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N), weight f) -
            (q : ℝ) ^ n / polyPhi C)| ≤
          (q : ℝ) ^ j * ((d : ℝ) ^ 2 + C₁ * (d:ℝ)^2 * (q : ℝ) ^ ((239:ℝ)*d/250-j)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _C ∈ (monics F j).filter (fun C => IsCoprime C N),
              ((d : ℝ) ^ 2 + C₁ * (d:ℝ)^2 * (q : ℝ) ^ ((239:ℝ)*d/250-j)) :=
              Finset.sum_le_sum hC_bound
          _ = (((monics F j).filter (fun C => IsCoprime C N)).card : ℝ) *
                ((d : ℝ) ^ 2 + C₁ * (d:ℝ)^2 * (q : ℝ) ^ ((239:ℝ)*d/250-j)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (q : ℝ) ^ j * _ := by
              gcongr
              have hc : ((monics F j).filter (fun C => IsCoprime C N)).card ≤ Fintype.card F ^ j :=
                (Finset.card_filter_le _ _).trans (card_monics_le j)
              exact_mod_cast hc
      have hqj_le : (q : ℝ) ^ j ≤ (q : ℝ) ^ ((239:ℝ)*d/250) := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le hq1
        have : 12 * j ≤ 11 * d := by dsimp [K, d] at *; omega
        have : 12 * (j : ℝ) ≤ 11 * (d : ℝ) := by exact_mod_cast this
        linarith
      have hqnj_le : (q : ℝ) ^ j * (q : ℝ) ^ ((239:ℝ)*d/250-j) ≤ (q : ℝ) ^ ((239:ℝ)*d/250) := by
        rw [← Real.rpow_natCast (q : ℝ) j, ← Real.rpow_add hq0]
        apply Real.rpow_le_rpow_of_exponent_le hq1
        linarith
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      calc (j : ℝ) * |∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ((∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N), weight f) -
              (q : ℝ) ^ n / polyPhi C)|
          ≤ (d : ℝ) * ((q : ℝ) ^ j * ((d : ℝ) ^ 2 + C₁ * (d:ℝ)^2 * (q : ℝ) ^ ((239:ℝ)*d/250-j))) := by
            exact mul_le_mul (by exact_mod_cast (hjK.trans hK_le)) hsumC (abs_nonneg _) (by positivity)
        _ = (d : ℝ) ^ 3 * (q : ℝ) ^ j +
            C₁ * ((d : ℝ) ^ 3 * (1 : ℝ) * ((q : ℝ) ^ j * (q : ℝ) ^ ((239:ℝ)*d/250-j))) := by ring
        _ ≤ (d : ℝ) ^ 3 * ((1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250)) +
            C₁ * ((d : ℝ) ^ 3 * (1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250)) := by
            apply add_le_add
            · calc (d : ℝ) ^ 3 * (q : ℝ) ^ j
                  ≤ (d : ℝ) ^ 3 * (q : ℝ) ^ ((239:ℝ)*d/250) := mul_le_mul_of_nonneg_left hqj_le (by positivity)
                _ = (d : ℝ) ^ 3 * (1 * (q : ℝ) ^ ((239:ℝ)*d/250)) := by ring
                _ ≤ (d : ℝ) ^ 3 * ((1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250)) := by gcongr
            · apply mul_le_mul_of_nonneg_left _ hC₁pos.le
              exact mul_le_mul_of_nonneg_left hqnj_le (by positivity)
        _ = (1 + C₁) * ((d : ℝ) ^ 3 * (1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250)) := by ring
    calc ∑ j ∈ Finset.Icc 1 K, |(j : ℝ) * ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ((∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N), weight f) -
              (q : ℝ) ^ n / polyPhi C)|
        ≤ ∑ _j ∈ Finset.Icc 1 K, (1 + C₁) * ((d : ℝ) ^ 3 * (1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250)) :=
          Finset.sum_le_sum hj_short
      _ = ((Finset.Icc 1 K).card : ℝ) * ((1 + C₁) * ((d : ℝ) ^ 3 * (1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250))) := by simp
      _ ≤ (d : ℝ) * ((1 + C₁) * ((d : ℝ) ^ 3 * (1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250))) := by
          gcongr; exact_mod_cast (show (Finset.Icc 1 K).card ≤ d by rw [Nat.card_Icc]; omega)
      _ = (1 + C₁) * ((d : ℝ) ^ 4 * (1 : ℝ) * (q : ℝ) ^ ((239:ℝ)*d/250)) := by ring
      _ ≤ (1 + C₁) * (q : ℝ) ^ ((23 : ℝ) * d / 24) := by gcongr; exact absorb_fine hq d (by omega)
  
  have hmain_err : |mainApprox - (q : ℝ) ^ n * ∏' p : Polynomial F, localFactor N p| ≤
      16 * (q : ℝ) ^ ((23 : ℝ) * d / 24) := by
    dsimp [mainApprox]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) ^ n)]
    have hss0 := singular_series_main_term_error hN hq9 K
    have hss : _ ≤ 16 * ((K : ℝ) + 1) * (2 : ℝ) ^ d * (Real.sqrt (q : ℝ))⁻¹ ^ K := hss0.trans (by
      have hh : N.natDegree ≤ d := by omega
      gcongr; norm_num)
    have hq_exp : (q : ℝ) ^ n * (Real.sqrt (q : ℝ))⁻¹ ^ K ≤ (q : ℝ) ^ ((11 : ℝ) * d / 12) := by
      have hsqrt : (Real.sqrt (q : ℝ))⁻¹ ^ K = (q : ℝ) ^ (-(K : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hq0.le, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
        congr 1; ring
      rw [hsqrt, ← Real.rpow_natCast (q : ℝ) n, ← Real.rpow_add hq0]
      apply Real.rpow_le_rpow_of_exponent_le hq1
      have hK_lo : 12 * n - 6 * K ≤ 11 * d := by dsimp [K, d]; omega
      have hK_lo_R : 12 * (n : ℝ) - 6 * (K : ℝ) ≤ 11 * (d : ℝ) := by
        have : 12 * n ≤ 11 * d + 6 * K := by dsimp [K, d]; omega
        have h' : 12 * (n : ℝ) ≤ 11 * (d : ℝ) + 6 * (K : ℝ) := by exact_mod_cast this
        linarith
      linarith
    have h2d : ((K : ℝ) + 1) * (2 : ℝ) ^ d ≤ (d : ℝ) ^ 4 * (10 : ℝ) ^ (6 * d) := by
      have hK1 : (K : ℝ) + 1 ≤ (d : ℝ) ^ 4 := by
        have h1 : (K : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show K + 1 ≤ d by dsimp [K, d]; omega)
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        calc (K : ℝ) + 1 ≤ (d : ℝ) := h1
          _ = (d : ℝ) ^ 1 := by simp
          _ ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1 (by decide)
      have h2 : (2 : ℝ) ^ d ≤ (10 : ℝ) ^ (6 * d) := by
        calc (2 : ℝ) ^ d ≤ ((10 : ℝ) ^ 6) ^ d := by gcongr; norm_num
          _ = (10 : ℝ) ^ (6 * d) := (pow_mul _ _ _).symm
      exact mul_le_mul hK1 h2 (by positivity) (by positivity)
    calc (q : ℝ) ^ n * |(-∑ j ∈ Finset.Icc 1 K, (j : ℝ) * coprimeMuPhiSum N j) -
          ∏' p : Polynomial F, localFactor N p|
        ≤ (q : ℝ) ^ n * (16 * ((K : ℝ) + 1) * (2 : ℝ) ^ d * (Real.sqrt (q : ℝ))⁻¹ ^ K) :=
          mul_le_mul_of_nonneg_left hss (by positivity)
      _ = 16 * (((K : ℝ) + 1) * (2 : ℝ) ^ d) * ((q : ℝ) ^ n * (Real.sqrt (q : ℝ))⁻¹ ^ K) := by ring
      _ ≤ 16 * ((d : ℝ) ^ 4 * (10 : ℝ) ^ (6 * d)) * (q : ℝ) ^ ((11 : ℝ) * d / 12) := by gcongr
      _ = 16 * ((d : ℝ) ^ 4 * (10 : ℝ) ^ (6 * d) * (q : ℝ) ^ ((11 : ℝ) * d / 12)) := by ring
      _ ≤ 16 * (q : ℝ) ^ ((23 : ℝ) * d / 24) := by gcongr; exact absorb_prefactors hq d

  have hsum := (abs_sub_le shortSum mainApprox ((q:ℝ)^n * ∏' p : Polynomial F, localFactor N p)).trans
    (add_le_add hshort_err hmain_err)
  have hpow : (q:ℝ)^((23:ℝ)*d/24) = (q:ℝ)^((23:ℝ)/24) * (q:ℝ)^((23:ℝ)*n/24) := by
    rw [← Real.rpow_add hq0]
    congr 1
    dsimp [d]
    push_cast
    ring
  rw [hpow] at hsum
  dsimp [shortSum] at hsum
  convert hsum using 1; ring

end
end GouTwin
end

section
namespace GouTwin
open Polynomial PolynomialGoldbach PolynomialGoldbach.Balance
open scoped BigOperators
noncomputable section
noncomputable local instance (pg : Prop) : Decidable pg := Classical.propDecidable pg
noncomputable local instance (Tg : Type*) : DecidableEq Tg := Classical.decEq Tg
variable {F : Type} [Field F] [Fintype F]

omit [Fintype F] in
private theorem twin_degree_lt_coe_iff {p : Polynomial F} {L : ℕ} :
    p.degree < (L : WithBot ℕ) ↔ ∀ m, L ≤ m → p.coeff m = 0 := by
  constructor
  · intro h m hm
    exact coeff_eq_zero_of_degree_lt (h.trans_le (WithBot.coe_le_coe.mpr hm))
  · intro h
    by_cases hp : p = 0
    · simp [hp]
    · rw [degree_eq_natDegree hp]
      apply WithBot.coe_lt_coe.mpr
      by_contra! hle
      exact leadingCoeff_ne_zero.mpr hp (h p.natDegree hle)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem affine_twin_parameterization {d j k : ℕ} (_hd : 3 ≤ d) (hjk : k + 1 ≤ j) (hjd : j ≤ d)
    {N B Q : Polynomial F} (hN : N ≠ 0) (hNd : N.natDegree < d) (hB : B ∈ monics F (d - j))
    (hQ : Q ∈ monics F k) (hBQ : IsCoprime B Q) (hBQN : IsCoprime (B * Q) N) :
    let n := d
    let L := j - k
    ∃ (b₁ b₂ : Polynomial F),
      b₁ ∈ monics F j ∧ b₂ ∈ monics F (n - k) ∧
      Q * b₂ - B * b₁ = -N ∧
      IsCoprime Q b₁ ∧
      (∀ w ∈ polyDegLt F L,
        Q * w + b₁ ∈ monics F j ∧
        B * w + b₂ ∈ monics F (n - k) ∧
        B * (Q * w + b₁) = N + Q * (B * w + b₂) ∧
        (IsCoprime (Q * w + b₁) N ↔ IsCoprime (B * w + b₂) N)) ∧
      (∀ C ∈ monics F j, ∀ Z ∈ monics F (n - k), B * C = N + Q * Z →
        ∃! w, w ∈ polyDegLt F L ∧ Q * w + b₁ = C ∧ B * w + b₂ = Z) := by
  intro n L
  obtain ⟨hBm, hBd⟩ := (mem_monics B (d - j)).mp hB
  obtain ⟨hQm, hQd⟩ := (mem_monics Q k).mp hQ
  obtain ⟨s, t, hst⟩ := hBQ
  let u := (s * N) %ₘ Q
  have hu_lt : u.degree < (k : WithBot ℕ) := by
    have hlt := degree_modByMonic_lt (s * N) hQm
    rwa [degree_eq_natDegree hQm.ne_zero, hQd] at hlt
  have hQ_dvd : Q ∣ N - B * u := by
    have hmod : Q ∣ u - s * N := dvd_modByMonic_sub (s * N) Q
    obtain ⟨r, hr⟩ := hmod
    refine ⟨t * N - B * r, ?_⟩
    linear_combination -N * hst - B * hr
  have hBu_lt : (B * u).degree < (d : WithBot ℕ) := by
    by_cases hu0 : u = 0
    · simp [hu0]
    · rw [degree_mul, degree_eq_natDegree hBm.ne_zero, hBd]
      have hdeg_add : ((d - j : ℕ) : WithBot ℕ) + u.degree < ((d - j + k : ℕ) : WithBot ℕ) := by
        rw [Nat.cast_add]
        exact WithBot.add_lt_add_left WithBot.coe_ne_bot hu_lt
      have hle_d : d-j+k <= d := by omega
      exact hdeg_add.trans_le (WithBot.coe_le_coe.mpr hle_d)
  have hN_lt : N.degree < (d : WithBot ℕ) := by
    rw [degree_eq_natDegree hN]
    exact WithBot.coe_lt_coe.mpr hNd
  have hRdvd : Q ∣ B * u - N := by
    obtain ⟨r, hr⟩ := hQ_dvd
    exact ⟨-r, by linear_combination -hr⟩
  let R₀ := (B * u - N) /ₘ Q
  have hR₀mul : Q * R₀ = B * u - N := by
    have hmod := (modByMonic_eq_zero_iff_dvd hQm).mpr hRdvd
    have hdiv := modByMonic_add_div (B * u - N) Q
    rw [hmod, zero_add] at hdiv
    exact hdiv
  have hR₀_lt : R₀.degree < ((d-k : ℕ) : WithBot ℕ) := by
    by_cases h0 : R₀ = 0
    · simp [h0]
    · have hh : (B * u - N).degree < (d : WithBot ℕ) :=
        (degree_sub_le _ _).trans_lt (max_lt hBu_lt hN_lt)
      rw [← hR₀mul, degree_mul, degree_eq_natDegree hQm.ne_zero, hQd,
        degree_eq_natDegree h0, ← Nat.cast_add] at hh
      rw [degree_eq_natDegree h0]
      have hNat : k + R₀.natDegree < d := WithBot.coe_lt_coe.mp hh
      exact WithBot.coe_lt_coe.mpr (show R₀.natDegree < d-k by omega)
  let V₀ : Polynomial F := X ^ L
  have hV₀_mon : V₀.Monic := monic_X_pow _
  have hV₀_deg : V₀.natDegree = j - k := natDegree_X_pow _
  let b₁ := u + Q * V₀
  let b₂ := R₀ + B * V₀
  have hQV₀_mon : (Q * V₀).Monic := hQm.mul hV₀_mon
  have hQV₀_deg : (Q * V₀).natDegree = j := by
    rw [natDegree_mul hQm.ne_zero hV₀_mon.ne_zero, hQd, hV₀_deg]; omega
  have hb₁_mem : b₁ ∈ monics F j := by
    rw [mem_monics]
    have hlt : u.degree < (Q * V₀).degree := by
      rw [degree_eq_natDegree hQV₀_mon.ne_zero, hQV₀_deg]
      have hkj : k ≤ j := by omega
      exact hu_lt.trans_le (WithBot.coe_le_coe.mpr hkj)
    exact ⟨hQV₀_mon.add_of_right hlt,
      (natDegree_eq_of_degree_eq (degree_add_eq_right_of_degree_lt hlt)).trans hQV₀_deg⟩
  have hb₂_mem : b₂ ∈ monics F (n - k) := by
    rw [mem_monics]
    have hm : (B * V₀).Monic := hBm.mul hV₀_mon
    have hdg : (B * V₀).natDegree = n-k := by
      rw [natDegree_mul hBm.ne_zero hV₀_mon.ne_zero, hBd, hV₀_deg]
      dsimp [n]; omega
    have hh : R₀.degree < (B * V₀).degree := by
      rw [degree_eq_natDegree hm.ne_zero, hdg]
      exact hR₀_lt
    exact ⟨hm.add_of_right hh,
      (natDegree_eq_of_degree_eq (degree_add_eq_right_of_degree_lt hh)).trans hdg⟩
  have hbez : Q * b₂ - B * b₁ = -N := by
    dsimp [b₁,b₂]
    linear_combination hR₀mul
  have hQb₁ : IsCoprime Q b₁ := by
    have hQN : IsCoprime Q N := (IsCoprime.mul_left_iff.mp hBQN).2
    obtain ⟨x, y, hxy⟩ := hQN
    refine ⟨x - y * b₂, y * B, ?_⟩
    linear_combination hxy - y * hbez
  refine ⟨b₁, b₂, hb₁_mem, hb₂_mem, hbez, hQb₁, ?_, ?_⟩
  · intro w hw
    have hw_lt : w.degree < (L : WithBot ℕ) := (mem_polyDegLt w).mp hw
    obtain ⟨hb₁m, hb₁d⟩ := (mem_monics b₁ j).mp hb₁_mem
    obtain ⟨hb₂m, hb₂d⟩ := (mem_monics b₂ (n - k)).mp hb₂_mem
    have hQw_lt : (Q * w).degree < b₁.degree := by
      rw [degree_eq_natDegree hb₁m.ne_zero, hb₁d]
      by_cases hw0 : w = 0
      · simp [hw0]
      · rw [degree_mul, degree_eq_natDegree hQm.ne_zero, hQd]
        have h1 : ((k : ℕ) : WithBot ℕ) + w.degree < ((k + L : ℕ) : WithBot ℕ) := by
          rw [Nat.cast_add]; exact WithBot.add_lt_add_left WithBot.coe_ne_bot hw_lt
        have hkLj : k + L ≤ j := by dsimp [L]; omega
        exact h1.trans_le (WithBot.coe_le_coe.mpr hkLj)
    have hBw_lt : (B * w).degree < b₂.degree := by
      rw [degree_eq_natDegree hb₂m.ne_zero, hb₂d]
      by_cases hw0 : w = 0
      · simp [hw0]
      · rw [degree_mul, degree_eq_natDegree hBm.ne_zero, hBd]
        have h1 : ((d - j : ℕ) : WithBot ℕ) + w.degree < ((d - j + L : ℕ) : WithBot ℕ) := by
          rw [Nat.cast_add]; exact WithBot.add_lt_add_left WithBot.coe_ne_bot hw_lt
        have hle : d - j + L ≤ n - k := by dsimp [n, L]; omega
        exact h1.trans_le (WithBot.coe_le_coe.mpr hle)
    have hCmem : Q * w + b₁ ∈ monics F j := by
      rw [mem_monics]
      exact ⟨hb₁m.add_of_right hQw_lt,
        (natDegree_eq_of_degree_eq (degree_add_eq_right_of_degree_lt hQw_lt)).trans hb₁d⟩
    have hZmem : B * w + b₂ ∈ monics F (n - k) := by
      rw [mem_monics]
      exact ⟨hb₂m.add_of_right hBw_lt,
        (natDegree_eq_of_degree_eq (degree_add_eq_right_of_degree_lt hBw_lt)).trans hb₂d⟩
    have hrel : B * (Q * w + b₁) = N + Q * (B * w + b₂) := by linear_combination -hbez
    have hcop_iff : IsCoprime (Q * w + b₁) N ↔ IsCoprime (B * w + b₂) N := by
      have hBN : IsCoprime B N := (IsCoprime.mul_left_iff.mp hBQN).1
      have hQN : IsCoprime Q N := (IsCoprime.mul_left_iff.mp hBQN).2
      constructor
      · intro hCN
        have hBCN : IsCoprime (B * (Q * w + b₁)) N := hBN.mul_left hCN
        obtain ⟨x, y, hxy⟩ := hBCN
        refine ⟨x * Q, y + x, ?_⟩
        linear_combination hxy - x * hrel
      · intro hZN
        have hQZN : IsCoprime (Q * (B * w + b₂)) N := hQN.mul_left hZN
        obtain ⟨x, y, hxy⟩ := hQZN
        refine ⟨x * B, y - x, ?_⟩
        linear_combination hxy + x * hrel
    exact ⟨hCmem, hZmem, hrel, hcop_iff⟩
  · intro C hC Z hZ hBC
    obtain ⟨hCm, hCd⟩ := (mem_monics C j).mp hC
    obtain ⟨hZm, hZd⟩ := (mem_monics Z (n - k)).mp hZ
    obtain ⟨hb₂m, hb₂d⟩ := (mem_monics b₂ (n - k)).mp hb₂_mem
    have hdiff : B * (C - b₁) = Q * (Z - b₂) := by linear_combination hBC + hbez
    have hQB : IsCoprime Q B := ⟨t, s, by linear_combination hst⟩
    have hQ_dvd_C : Q ∣ C - b₁ := hQB.dvd_of_dvd_mul_left ⟨Z - b₂, hdiff⟩
    obtain ⟨w, hw⟩ := hQ_dvd_C
    have hCeq : Q * w + b₁ = C := by linear_combination -hw
    have hZeq : B * w + b₂ = Z := by
      have hQmul : Q * (Z - b₂) = Q * (B * w) := by
        rw [← hdiff, hw]; ring
      have hsub := mul_left_cancel₀ hQm.ne_zero hQmul
      linear_combination -hsub
    have hw_mem : w ∈ polyDegLt F L := by
      rw [mem_polyDegLt]
      by_cases hw0 : w = 0
      · simp [hw0]
      · have hBw_eq : B * w = Z - b₂ := by linear_combination hZeq
        have hb₂Z_lt : (Z - b₂).degree < ((n - k : ℕ) : WithBot ℕ) := by
          apply twin_degree_lt_coe_iff.mpr
          intro m hm
          rw [coeff_sub]
          rcases eq_or_lt_of_le hm with rfl | hgt
          · rw [← hZd, ← leadingCoeff, hZm.leadingCoeff, hZd, ← hb₂d, ← leadingCoeff, hb₂m.leadingCoeff, sub_self]
          · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
        rw [← hBw_eq, degree_mul, degree_eq_natDegree hBm.ne_zero, hBd,
          degree_eq_natDegree hw0] at hb₂Z_lt
        have hlt_nat : d - j + w.natDegree < n - k := by
          rw [← Nat.cast_add] at hb₂Z_lt
          exact WithBot.coe_lt_coe.mp hb₂Z_lt
        rw [degree_eq_natDegree hw0]
        apply WithBot.coe_lt_coe.mpr
        dsimp [n, L] at *; omega
    refine ⟨w, ⟨hw_mem, hCeq, hZeq⟩, ?_⟩
    rintro w' ⟨_, hC', _⟩
    have hQw : Q * w' = Q * w := by linear_combination hC' - hCeq
    exact mul_left_cancel₀ hQm.ne_zero hQw

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem twin_long_lane_sum_bound
    (hMob : TwinFineLongLarge)
    (F : Type) [Field F] [Fintype F] (hodd : Odd (Fintype.card F)) (hq : 10^200 < Fintype.card F)
    {d : ℕ} (hd : 91 ≤ d) {N : Polynomial F} (hN : N ≠ 0) (hNd : N.natDegree < d) :
    let n := d
    let K := 39 * n / 50
    let q := (Fintype.card F : ℝ)
    |∑ j ∈ Finset.Icc (K + 1) d, (j : ℝ) *
        ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
          polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N),
            weight f| ≤
      2 * q ^ 4 * q ^ ((23 : ℝ) * d / 24) := by
  intro n K q
  have hqR : (10 : ℝ) ^ 200 < q := by dsimp [q]; exact_mod_cast hq
  have hq0 : 0 < q := lt_trans (by positivity) hqR
  have hq1 : 1 ≤ q := by linarith
  have hMobF := hMob F hodd hq

  have hblock : ∀ (j k : ℕ), K + 1 ≤ j → j ≤ d → k ≤ n / 2 →
      let pairs := ((monics F (d - j) ×ˢ monics F k).filter
        (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N))
      (∑ BQ ∈ pairs, |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
          (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
          polyMu CZ.1| ≤
        q ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250)) ∧
      (∑ BQ ∈ pairs, |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
          (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
          polyMu CZ.1 * polyMu CZ.2| ≤
        q ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250)) := by
    intro j k hjlo hjhi hkle pairs
    have hjk : k + 1 ≤ j := by dsimp [K, n] at *; omega
    let L := j - k
    have hcards : (pairs.card : ℝ) ≤ q ^ (d - j + k) := by
      have h1 : pairs.card ≤ (monics F (d - j) ×ˢ monics F k).card := Finset.card_filter_le _ _
      rw [Finset.card_product, card_monics, card_monics, ← pow_add] at h1
      dsimp [q]; exact_mod_cast h1
    have h_exp_L : q ^ (d - j + k) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4) ≤ q ^ 4 * q ^ ((239 : ℝ) * d / 250) := by
      rw [← Real.rpow_natCast q (d - j + k), ← Real.rpow_add hq0,
        show q ^ 4 * q ^ ((239 : ℝ) * d / 250) = q ^ ((4 : ℝ) + (239 : ℝ) * d / 250) by
          rw [← Real.rpow_natCast q 4, ← Real.rpow_add hq0]; norm_num]
      apply Real.rpow_le_rpow_of_exponent_le hq1
      have hsum_nat : d - j + k + L = n := by dsimp [n, L]; omega
      have hsum_R : ((d - j + k : ℕ) : ℝ) + (L : ℝ) = (n : ℝ) := by exact_mod_cast hsum_nat
      have hn_R : (n : ℝ) = (d : ℝ) := rfl
      linarith
    have hper : ∀ BQ ∈ pairs,
        (|∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), polyMu CZ.1| ≤
          (1:ℝ) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4)) ∧
        (|∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
            polyMu CZ.1 * polyMu CZ.2| ≤
          (1:ℝ) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4)) := by
      intro BQ hBQ
      obtain ⟨hBQm, hBQcop, hBQN⟩ := Finset.mem_filter.mp hBQ
      obtain ⟨hB, hQ⟩ := Finset.mem_product.mp hBQm
      obtain ⟨hBm, hBd⟩ := (mem_monics BQ.1 (d - j)).mp hB
      obtain ⟨hQm, hQd⟩ := (mem_monics BQ.2 k).mp hQ
      obtain ⟨b₁, b₂, hb₁, hb₂, hbez, hQb₁, hfwd, hbij⟩ :=
        affine_twin_parameterization (by omega) hjk hjhi hN hNd hB hQ hBQcop hBQN
      obtain ⟨hb₁m, hb₁d⟩ := (mem_monics b₁ j).mp hb₁
      obtain ⟨hb₂m, hb₂d⟩ := (mem_monics b₂ (n - k)).mp hb₂

      have hreindex (g : Polynomial F → Polynomial F → ℝ) :
          (∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), g CZ.1 CZ.2) =
          ∑ w ∈ polyDegLt F L,
            if IsCoprime (BQ.2 * w + b₁) N then g (BQ.2 * w + b₁) (BQ.1 * w + b₂) else 0 := by
        rw [← Finset.sum_filter]
        symm
        apply Finset.sum_bij (fun w _ => (BQ.2 * w + b₁, BQ.1 * w + b₂))
        · intro w hw
          obtain ⟨hwL, hcop1⟩ := Finset.mem_filter.mp hw
          obtain ⟨hCm, hZm, hrel, hiff⟩ := hfwd w hwL
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hCm, hZm⟩, hrel, hiff.mp hcop1⟩
        · intro w1 _ w2 _ heq
          have h1 : BQ.2 * w1 + b₁ = BQ.2 * w2 + b₁ := congrArg Prod.fst heq
          exact mul_left_cancel₀ hQm.ne_zero (add_right_cancel h1)
        · intro CZ hCZ
          obtain ⟨hCZm, hrel, hcop2⟩ := Finset.mem_filter.mp hCZ
          obtain ⟨hC, hZ⟩ := Finset.mem_product.mp hCZm
          obtain ⟨w, ⟨hwL, hCeq, hZeq⟩, _⟩ := hbij CZ.1 hC CZ.2 hZ hrel
          have hcop1 : IsCoprime (BQ.2 * w + b₁) N := (hfwd w hwL).2.2.2.mpr (hZeq.symm ▸ hcop2)
          exact ⟨w, Finset.mem_filter.mpr ⟨hwL, hcop1⟩, Prod.ext hCeq hZeq⟩
        · intro _ _; rfl
      have hcop12 : IsCoprime BQ.2 BQ.1 := hBQcop.symm
      have hcop12N : IsCoprime (BQ.2 * BQ.1) N := by simpa [mul_comm] using hBQN
      have hdet : BQ.2 * b₂ - BQ.1 * b₁ = -N := hbez
      have hM := hMobF d j k hd hjlo hjhi hkle N BQ.1 BQ.2 b₁ b₂ hN hNd hB hQ hb₁ hb₂
        hQb₁ hcop12 hcop12N hdet
      constructor
      · rw [hreindex (fun C _ => polyMu C)]
        simpa only [one_mul] using hM.1
      · have h2eq : (∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
            polyMu CZ.1 * polyMu CZ.2) =
            ∑ w ∈ polyDegLt F L,
              if IsCoprime (BQ.2 * w + b₁) N ∧ IsCoprime (BQ.1 * w + b₂) N then
                polyMu (BQ.2 * w + b₁) * polyMu (BQ.1 * w + b₂) else 0 := by
          rw [hreindex (fun C Z => polyMu C * polyMu Z)]
          apply Finset.sum_congr rfl
          intro w hw
          have hiff := (hfwd w hw).2.2.2
          by_cases h1 : IsCoprime (BQ.2 * w + b₁) N
          · simp only [h1, hiff.mp h1, and_self, ↓reduceIte]
          · simp only [h1, false_and, ↓reduceIte]
        rw [h2eq]
        simpa only [one_mul] using hM.2
    constructor
    · calc ∑ BQ ∈ pairs, |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), polyMu CZ.1|
          ≤ ∑ _BQ ∈ pairs, (1:ℝ) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4) :=
            Finset.sum_le_sum (fun BQ hBQ => (hper BQ hBQ).1)
        _ = (pairs.card : ℝ) * ((1:ℝ) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4)) := by simp
        _ ≤ q ^ (d - j + k) * ((1:ℝ) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4)) := by gcongr
        _ = (1:ℝ) * (q ^ (d - j + k) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4)) := by ring
        _ ≤ (1:ℝ) * (q ^ 4 * q ^ ((239 : ℝ) * d / 250)) := by gcongr
        _ = q ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250) := by ring
    · calc ∑ BQ ∈ pairs, |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
            polyMu CZ.1 * polyMu CZ.2|
          ≤ ∑ _BQ ∈ pairs, (1:ℝ) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4) :=
            Finset.sum_le_sum (fun BQ hBQ => (hper BQ hBQ).2)
        _ = (pairs.card : ℝ) * ((1:ℝ) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4)) := by simp
        _ ≤ q ^ (d - j + k) * ((1:ℝ) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4)) := by gcongr
        _ = (1:ℝ) * (q ^ (d - j + k) * q ^ ((L:ℝ)-11*(d:ℝ)/250+4)) := by ring
        _ ≤ (1:ℝ) * (q ^ 4 * q ^ ((239 : ℝ) * d / 250)) := by gcongr
        _ = q ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250) := by ring

  have hj_bound : ∀ j ∈ Finset.Icc (K + 1) d,
      |∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
        polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N), weight f| ≤
      2 * (d : ℝ) ^ 2 * q ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250) := by
    intro j hj
    obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj

    have hreindex_half (M : ℕ) (hMle : M ≤ n / 2) (wfn : Polynomial F → Polynomial F → Polynomial F → ℝ)
        (hwfn_mul : ∀ Q C Z, wfn Q C Z = wfn Q C Z) :
        (∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
          polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N),
            ∑ Q ∈ (monicDivisors f).filter (fun Q => Q.natDegree ≤ M), wfn Q C (f /ₘ Q)) =
        ∑ k ∈ Finset.range (M + 1),
          ∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
            (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
            ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
              (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
              polyMu CZ.1 * wfn BQ.2 CZ.1 CZ.2 := by

      let LHS_set := ((monics F j).filter (fun C => IsCoprime C N)).sigma (fun C =>
        ((monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N)).sigma (fun f =>
          (monicDivisors f).filter (fun Q => Q.natDegree ≤ M)))
      let RHS_set := (Finset.range (M + 1)).sigma (fun k =>
        ((monics F (d - j) ×ˢ monics F k).filter
          (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)).sigma (fun BQ =>
            (monics F j ×ˢ monics F (n - k)).filter
              (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N)))
      have hL : (∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
          polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N),
            ∑ Q ∈ (monicDivisors f).filter (fun Q => Q.natDegree ≤ M), wfn Q C (f /ₘ Q)) =
          ∑ x ∈ LHS_set, polyMu x.1 * wfn x.2.2 x.1 (x.2.1 /ₘ x.2.2) := by
        dsimp [LHS_set]
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro C _
        rw [Finset.mul_sum, Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro f _
        rw [Finset.mul_sum]
      have hR : (∑ k ∈ Finset.range (M + 1),
          ∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
            (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
            ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
              (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
              polyMu CZ.1 * wfn BQ.2 CZ.1 CZ.2) =
          ∑ y ∈ RHS_set, polyMu y.2.2.1 * wfn y.2.1.2 y.2.2.1 y.2.2.2 := by
        dsimp [RHS_set]
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_sigma]
      rw [hL, hR]
      apply Finset.sum_bij (fun x _ =>
        ⟨x.2.2.natDegree, ⟨((x.2.1 + N) /ₘ x.1, x.2.2), (x.1, x.2.1 /ₘ x.2.2)⟩⟩)
      · intro x hx
        rcases x with ⟨C, f, Q⟩
        simp only [LHS_set, Finset.mem_sigma, Finset.mem_filter] at hx
        obtain ⟨⟨hC, hCN⟩, ⟨⟨hf, hCdiv, hfN⟩, ⟨hQdiv, hQle⟩⟩⟩ := hx
        obtain ⟨hCm, hCd⟩ := (mem_monics C j).mp hC
        obtain ⟨hfm, hfd⟩ := (mem_monics f n).mp hf
        have hQ' := (mem_monicDivisors hfm.ne_zero).mp hQdiv
        have hlt : N.natDegree < f.natDegree := by rw [hfd]; exact hNd
        have hgm : (f + N).Monic := hfm.add_of_left (degree_lt_degree hlt)
        have hgd : (f + N).natDegree = d := (natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt (degree_lt_degree hlt))).trans hfd
        have hBinfo := monic_divByMonic_of_dvd hgm hCm hCdiv
        have hZinfo := monic_divByMonic_of_dvd hfm hQ'.1 hQ'.2
        have hBmem : (f + N) /ₘ C ∈ monics F (d - j) := (mem_monics _ _).mpr ⟨hBinfo.1, by omega⟩
        have hQmem : Q ∈ monics F Q.natDegree := (mem_monics _ _).mpr ⟨hQ'.1, rfl⟩
        have hZmem : f /ₘ Q ∈ monics F (n - Q.natDegree) := (mem_monics _ _).mpr ⟨hZinfo.1, by omega⟩
        have hBC : ((f + N) /ₘ C) * C = N + Q * (f /ₘ Q) := by
          rw [mul_comm, hBinfo.2.1, hZinfo.2.1]; ring
        have hQN : IsCoprime Q N := by
          obtain ⟨u, v, huv⟩ := hfN
          obtain ⟨r, hr⟩ := hQ'.2
          exact ⟨u * r, v, by linear_combination huv - u * hr⟩
        have hZN : IsCoprime (f /ₘ Q) N := by
          obtain ⟨u, v, huv⟩ := hfN
          exact ⟨u * Q, v, by linear_combination huv + u * hZinfo.2.1⟩
        have hBN : IsCoprime ((f + N) /ₘ C) N := by
          obtain ⟨u, v, huv⟩ := hfN
          exact ⟨u * C, v - u, by linear_combination huv + u * hBinfo.2.1⟩
        have hBQ : IsCoprime ((f + N) /ₘ C) Q := by
          obtain ⟨u, v, huv⟩ := hQN
          exact ⟨v * C, u - v * (f /ₘ Q), by linear_combination huv + v * hBC⟩
        simp only [RHS_set, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product]
        exact ⟨by omega, ⟨⟨⟨hBmem, hQmem⟩, hBQ, hBN.mul_left hQN⟩, ⟨⟨hC, hZmem⟩, hBC, hZN⟩⟩⟩
      · intro x1 hx1 x2 hx2 heq
        rcases x1 with ⟨C1, f1, Q1⟩
        rcases x2 with ⟨C2, f2, Q2⟩
        simp only [LHS_set, Finset.mem_sigma, Finset.mem_filter] at hx1 hx2
        have hfm1 := ((mem_monics f1 n).mp hx1.2.1.1).1
        have hfm2 := ((mem_monics f2 n).mp hx2.2.1.1).1
        have hQ1 := (mem_monicDivisors hfm1.ne_zero).mp hx1.2.2.1
        have hQ2 := (mem_monicDivisors hfm2.ne_zero).mp hx2.2.2.1
        have hZ1 := (monic_divByMonic_of_dvd hfm1 hQ1.1 hQ1.2).2.1
        have hZ2 := (monic_divByMonic_of_dvd hfm2 hQ2.1 hQ2.2).2.1
        have hQeq : Q1 = Q2 := by
          have := congrArg (fun y : Σ _ : ℕ, Σ BQ : Polynomial F × Polynomial F, Polynomial F × Polynomial F => y.2.1.2) heq
          exact this
        have hCeq : C1 = C2 := by
          have := congrArg (fun y : Σ _ : ℕ, Σ BQ : Polynomial F × Polynomial F, Polynomial F × Polynomial F => y.2.2.1) heq
          exact this
        have hZeq : f1 /ₘ Q1 = f2 /ₘ Q2 := by
          have := congrArg (fun y : Σ _ : ℕ, Σ BQ : Polynomial F × Polynomial F, Polynomial F × Polynomial F => y.2.2.2) heq
          exact this
        have hfeq : f1 = f2 := by rw [← hZ1, ← hZ2, hZeq, hQeq]
        subst hCeq hQeq hfeq
        rfl
      · intro y hy
        rcases y with ⟨k, ⟨B, Q⟩, ⟨C, Z⟩⟩
        simp only [RHS_set, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_product] at hy
        obtain ⟨hk, ⟨⟨⟨hB, hQ⟩, hBQ, hBQN⟩, ⟨⟨hC, hZ⟩, hBC, hZN⟩⟩⟩ := hy
        obtain ⟨hBm, hBd⟩ := (mem_monics B (d - j)).mp hB
        obtain ⟨hQm, hQd⟩ := (mem_monics Q k).mp hQ
        obtain ⟨hCm, hCd⟩ := (mem_monics C j).mp hC
        obtain ⟨hZm, hZd⟩ := (mem_monics Z (n - k)).mp hZ
        let f := Q * Z
        have hfm : f.Monic := hQm.mul hZm
        have hfd : f.natDegree = n := by
          rw [natDegree_mul hQm.ne_zero hZm.ne_zero, hQd, hZd]; omega
        have hfmem : f ∈ monics F n := (mem_monics f n).mpr ⟨hfm, hfd⟩
        have hQN : IsCoprime Q N := (IsCoprime.mul_left_iff.mp hBQN).2
        have hBN : IsCoprime B N := (IsCoprime.mul_left_iff.mp hBQN).1
        have hfN : IsCoprime f N := hQN.mul_left hZN
        have hCdiv : C ∣ f + N := ⟨B, by linear_combination -hBC⟩
        have hCN : IsCoprime C N := by
          obtain ⟨u, v, huv⟩ := hfN
          exact ⟨u * B, v - u, by linear_combination huv + u * hBC⟩
        have hQdiv : Q ∈ (monicDivisors f).filter (fun Q => Q.natDegree ≤ M) :=
          Finset.mem_filter.mpr ⟨(mem_monicDivisors hfm.ne_zero).mpr ⟨hQm, dvd_mul_right Q Z⟩, by omega⟩
        have hZ_div : f /ₘ Q = Z := by
          have hinfo := (monic_divByMonic_of_dvd hfm hQm (dvd_mul_right Q Z)).2.1
          exact mul_left_cancel₀ hQm.ne_zero hinfo
        have hB_div : (f + N) /ₘ C = B := by
          have hlt : N.natDegree < f.natDegree := by rw [hfd]; exact hNd
          have hgm : (f + N).Monic := hfm.add_of_left (degree_lt_degree hlt)
          have hinfo := (monic_divByMonic_of_dvd hgm hCm hCdiv).2.1
          exact mul_left_cancel₀ hCm.ne_zero (hinfo.trans (by linear_combination -hBC))
        refine ⟨⟨C, f, Q⟩, ?_, ?_⟩
        · simp only [LHS_set, Finset.mem_sigma, Finset.mem_filter]
          exact ⟨⟨hC, hCN⟩, ⟨⟨hfmem, hCdiv, hfN⟩, Finset.mem_filter.mp hQdiv⟩⟩
        · simp only [hQd, hB_div, hZ_div]
      · intro _ _; rfl

    have hswitch : (∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
        polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N), weight f) =
        - (∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N),
              ∑ Q ∈ (monicDivisors f).filter (fun Q => Q.natDegree ≤ n / 2),
                polyMu Q * (Q.natDegree : ℝ))
        - (∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N),
              ∑ Q ∈ (monicDivisors f).filter (fun Q => Q.natDegree ≤ (n - 1) / 2),
                polyMu (f /ₘ Q) * ((n - Q.natDegree : ℕ) : ℝ)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro C _
      rw [← mul_neg, ← mul_sub, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro f hf
      obtain ⟨hfm, hfd⟩ := (mem_monics f n).mp (Finset.mem_filter.mp hf).1
      have hsw := weight_divisor_switch hfm hfd (by dsimp [n]; omega)
      linarith
    rw [hswitch]
    rw [hreindex_half (n / 2) le_rfl (fun Q _ _ => polyMu Q * (Q.natDegree : ℝ)) (fun _ _ _ => rfl)]
    rw [hreindex_half ((n - 1) / 2) (by omega) (fun Q _ Z => polyMu Z * ((n - Q.natDegree : ℕ) : ℝ)) (fun _ _ _ => rfl)]

    have hS1 : |∑ k ∈ Finset.range (n / 2 + 1),
        ∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
          (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
          ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
            polyMu CZ.1 * (polyMu BQ.2 * (BQ.2.natDegree : ℝ))| ≤
        (d : ℝ) ^ 2 * q ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range (n / 2 + 1),
            |∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
              (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
              ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                polyMu CZ.1 * (polyMu BQ.2 * (BQ.2.natDegree : ℝ))|
          ≤ ∑ _k ∈ Finset.range (n / 2 + 1),
              (d : ℝ) * (q ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkle : k ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hinner : ∀ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
                (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
                |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                  (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                  polyMu CZ.1 * (polyMu BQ.2 * (BQ.2.natDegree : ℝ))| ≤
                (d : ℝ) * |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                  (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), polyMu CZ.1| := by
              intro BQ hBQ
              have hQd : BQ.2.natDegree = k :=
                ((mem_monics BQ.2 k).mp (Finset.mem_product.mp (Finset.mem_filter.mp hBQ).1).2).2
              rw [← Finset.sum_mul, abs_mul, abs_mul, hQd, show |(k : ℝ)| = (k : ℝ) from abs_of_nonneg (Nat.cast_nonneg k)]
              calc |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                      (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), polyMu CZ.1| *
                    (|polyMu BQ.2| * (k : ℝ))
                  ≤ |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                      (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N), polyMu CZ.1| *
                    (1 * (d : ℝ)) := by
                    gcongr
                    · exact abs_polyMu_le_one BQ.2
                    · exact_mod_cast (show k ≤ d by dsimp [n] at *; omega)
                _ = _ := by ring
            refine (Finset.sum_le_sum hinner).trans ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hblock j k hjlo hjhi hkle).1 (by positivity)
        _ = ((n / 2 + 1 : ℕ) : ℝ) * ((d : ℝ) * (q ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250))) := by simp
        _ ≤ (d : ℝ) * ((d : ℝ) * (q ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250))) := by
            gcongr; exact_mod_cast (show n / 2 + 1 ≤ d by dsimp [n]; omega)
        _ = _ := by ring
    have hS2 : |∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        ∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
          (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
          ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
            (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
            polyMu CZ.1 * (polyMu CZ.2 * ((n - BQ.2.natDegree : ℕ) : ℝ))| ≤
        (d : ℝ) ^ 2 * q ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
            |∑ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
              (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
              ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                polyMu CZ.1 * (polyMu CZ.2 * ((n - BQ.2.natDegree : ℕ) : ℝ))|
          ≤ ∑ _k ∈ Finset.range ((n - 1) / 2 + 1),
              (d : ℝ) * (q ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkle : k ≤ n / 2 := by
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hinner : ∀ BQ ∈ ((monics F (d - j) ×ˢ monics F k).filter
                (fun BQ => IsCoprime BQ.1 BQ.2 ∧ IsCoprime (BQ.1 * BQ.2) N)),
                |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                  (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                  polyMu CZ.1 * (polyMu CZ.2 * ((n - BQ.2.natDegree : ℕ) : ℝ))| ≤
                (d : ℝ) * |∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                  (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                  polyMu CZ.1 * polyMu CZ.2| := by
              intro BQ hBQ
              have hQd : BQ.2.natDegree = k :=
                ((mem_monics BQ.2 k).mp (Finset.mem_product.mp (Finset.mem_filter.mp hBQ).1).2).2
              have hfactor : (∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                  (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                  polyMu CZ.1 * (polyMu CZ.2 * ((n - BQ.2.natDegree : ℕ) : ℝ))) =
                  ((n - k : ℕ) : ℝ) * ∑ CZ ∈ (monics F j ×ˢ monics F (n - k)).filter
                    (fun CZ => BQ.1 * CZ.1 = N + BQ.2 * CZ.2 ∧ IsCoprime CZ.2 N),
                    polyMu CZ.1 * polyMu CZ.2 := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro CZ _; rw [hQd]; ring
              rw [hfactor, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              gcongr
              exact_mod_cast (show n - k ≤ d by dsimp [n]; omega)
            refine (Finset.sum_le_sum hinner).trans ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hblock j k hjlo hjhi hkle).2 (by positivity)
        _ = (((n - 1) / 2 + 1 : ℕ) : ℝ) * ((d : ℝ) * (q ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250))) := by simp
        _ ≤ (d : ℝ) * ((d : ℝ) * (q ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250))) := by
            gcongr; exact_mod_cast (show (n - 1) / 2 + 1 ≤ d by dsimp [n]; omega)
        _ = _ := by ring
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add hS1 hS2).trans_eq (by ring)

  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.Icc (K + 1) d, |(j : ℝ) *
          ∑ C ∈ (monics F j).filter (fun C => IsCoprime C N),
            polyMu C * ∑ f ∈ (monics F n).filter (fun f => C ∣ f + N ∧ IsCoprime f N), weight f|
      ≤ ∑ _j ∈ Finset.Icc (K + 1) d,
          (d : ℝ) * (2 * (d : ℝ) ^ 2 * q ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250)) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
        exact mul_le_mul (by exact_mod_cast (Finset.mem_Icc.mp hj).2) (hj_bound j hj)
          (abs_nonneg _) (by positivity)
    _ = ((Finset.Icc (K + 1) d).card : ℝ) *
          ((d : ℝ) * (2 * (d : ℝ) ^ 2 * q ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250))) := by simp
    _ ≤ (d : ℝ) * ((d : ℝ) * (2 * (d : ℝ) ^ 2 * q ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250))) := by
        gcongr
        exact_mod_cast (show (Finset.Icc (K + 1) d).card ≤ d by rw [Nat.card_Icc]; omega)
    _ = 2 * q ^ 4 * ((d : ℝ) ^ 4 * (1:ℝ) * q ^ ((239 : ℝ) * d / 250)) := by ring
    _ ≤ 2 * q ^ 4 * q ^ ((23 : ℝ) * d / 24) := by
        gcongr
        exact absorb_fine hq d (by omega)

end
end GouTwin
end

section
open Polynomial PolynomialGoldbach
open scoped BigOperators Classical

namespace GouTwin

noncomputable section

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem twin_large_from_ingredients
    (hAP : AstraSOfficialFineShort.OriginalPositiveDegreeAP)
    (hMob : TwinFineLongLarge) : TwinLargeBound := by
  classical
  intro F _ _ ho hq
  obtain ⟨B, hB, hShort⟩ := twin_short_error_of_AP hAP F ho hq
  let q : ℝ := Fintype.card F
  refine ⟨1+B+2*q^4, by positivity, ?_⟩
  intro n hn h hh hd
  let K := 39*n/50
  let total : ℝ := ∑ f ∈ monics F n, weight f * weight (f+h)
  let main : ℝ := q^n * ∏' p : Polynomial F, localFactor h p
  let tail : ℝ := ∑ j ∈ Finset.Icc (K+1) n, (j:ℝ) *
    ∑ C ∈ (monics F j).filter (fun C => IsCoprime C h),
      polyMu C * ∑ f ∈ (monics F n).filter
        (fun f => C ∣ f+h ∧ IsCoprime f h), weight f
  let powN : ℝ := q^((23:ℝ)*n/24)
  have hK : K ≤ n := by dsimp [K]; omega
  have hsplit : twinCoprimeSum h n = twinShortSum h n - tail := by
    rw [twin_coprime_eq_divisor_sum (N:=h) (by omega : 1≤n) hd]
    have hIcc : Finset.Icc 1 n = Finset.Icc 1 K ∪ Finset.Icc (K+1) n := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdis : Disjoint (Finset.Icc 1 K) (Finset.Icc (K+1) n) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      have := (Finset.mem_Icc.mp hj).2
      have := (Finset.mem_Icc.mp hj').1
      omega
    rw [hIcc, Finset.sum_union hdis]
    dsimp [twinShortSum, tail, K]
    ring
  have hlong := twin_long_lane_sum_bound hMob F ho hq (d:=n) hn (N:=h) hh hd
  change |tail| ≤ 2*q^4*powN at hlong
  have hs := hShort n hn h hh hd
  change |twinShortSum h n - main| ≤ B*powN at hs
  have hNon := twin_noncoprime_error hh hd
  change |total-twinCoprimeSum h n| ≤ (n:ℝ)^2 at hNon
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hq1 : (1:ℝ) ≤ q := by dsimp [q]; exact_mod_cast (show 1 ≤ Fintype.card F by omega)
  have hpow : 1 ≤ q^((239:ℝ)*n/250) :=
    Real.one_le_rpow hq1 (by positivity)
  have habsorb : (n:ℝ)^2 ≤ powN := by
    calc
      (n:ℝ)^2 ≤ (n:ℝ)^4 := pow_le_pow_right₀ hn1 (by norm_num)
      _ = (n:ℝ)^4 * (1:ℝ) := by ring
      _ ≤ (n:ℝ)^4 * 1 * q^((239:ℝ)*n/250) := by
        simpa using mul_le_mul_of_nonneg_left hpow (show 0≤(n:ℝ)^4 from by positivity)
      _ ≤ powN := PolynomialGoldbach.Balance.absorb_fine hq n (by omega)
  have hcombine :
      total - main = ((total-twinCoprimeSum h n) + (twinShortSum h n-main)) - tail := by
    rw [hsplit]
    ring
  change |total-main| ≤ (1+B+2*q^4)*powN
  rw [hcombine]
  calc
    |(total - twinCoprimeSum h n + (twinShortSum h n - main)) - tail|
        ≤ |total-twinCoprimeSum h n + (twinShortSum h n-main)| + |tail| :=
          abs_sub _ _
    _ ≤ |total-twinCoprimeSum h n| + |twinShortSum h n-main| + |tail| :=
      by linarith [abs_add_le (total - twinCoprimeSum h n) (twinShortSum h n-main)]
    _ ≤ powN + B*powN + 2*q^4*powN := add_le_add (add_le_add (hNon.trans habsorb) hs) hlong
    _ = (1+B+2*q^4)*powN := by ring

theorem twinTarget_proved : TwinTarget :=
  twinTarget_of_large (twin_large_from_ingredients
    (AstraSOfficialFineShort.original_positive_of_official
      (AstraSOfficialFineShort.positive_degree_of_official_two
        (AstraSOfficialFineShort.officialLiteral_to_two
          Conjectures.Goldbach.GouFunctionFieldSawinVonMangoldtFiveSixths)))
    twinFineLongLarge)

end

end GouTwin

theorem Conjectures.TwinPrimes.GouFunctionFieldPrimePairs :
by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
    let q := Fintype.card F
    Odd q → 10^200 < q →
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → F)).image (fun a =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.monomial i.1 (a i))
    let L := fun f : Polynomial F =>
      if h : ∃ (p : Polynomial F) (k : ℕ), p.Monic ∧ Irreducible p ∧ 0 < k ∧ f=p^k then
        ((Classical.choose h).natDegree : ℝ) else 0
    let S := fun D : Polynomial F => ∏' p : Polynomial F, if p.Monic ∧ Irreducible p then
      if p ∣ D then (1 - 1 / (q : ℝ) ^ p.natDegree)⁻¹
      else 1 - 1 / ((q : ℝ) ^ p.natDegree - 1)^2 else 1
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : Polynomial F, h ≠ 0 → h.natDegree < n →
      |(∑ f ∈ M n, L f * L (f+h)) - (q:ℝ)^n * S h| ≤ C * (q:ℝ)^((23:ℝ)*n/24) := by
  exact GouTwin.twinTarget_proved
end

