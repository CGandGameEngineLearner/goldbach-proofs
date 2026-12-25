import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped Classical

private theorem dense_future_records (f : ℕ → ℝ) (δ M : ℝ)
    (hδ : 0 < δ) (hM : 0 < M) (hf0 : f 0 = 0)
    (hlo : ∀ n : ℕ, δ * (n : ℝ) ≤ f n)
    (hstep : ∀ n, f (n+1) ≤ f n + M) :
    ∀ N : ℕ, δ / M * N ≤ (((Finset.range N).filter
      (fun s => ∀ h : ℕ, f s ≤ f (s+h))).card : ℝ) := by
  classical
  let E (s : ℕ) : Set ℝ := {y | ∃ j : ℕ, s ≤ j ∧ y = f j}
  let m (s : ℕ) := sInf (E s)
  let good (s : ℕ) : Prop := ∀ h : ℕ, f s ≤ f (s+h)
  have hne (s : ℕ) : (E s).Nonempty := ⟨f s,s,le_rfl,rfl⟩
  have hbd (s : ℕ) : BddBelow (E s) := by
    refine ⟨0,?_⟩
    rintro y ⟨j,hj,rfl⟩
    exact (mul_nonneg hδ.le (Nat.cast_nonneg j)).trans (hlo j)
  have hm (s : ℕ) (j : ℕ) (hj : s≤j) : m s≤f j :=
    csInf_le (hbd s) ⟨j,hj,rfl⟩
  have hml (s : ℕ) : δ*(s:ℝ)≤m s := by
    apply le_csInf (hne s)
    rintro y ⟨j,hj,rfl⟩
    exact (mul_le_mul_of_nonneg_left (show (s:ℝ)≤(j:ℝ) by exact_mod_cast hj) hδ.le).trans (hlo j)
  have hmono (s : ℕ) : m s≤m (s+1) := by
    apply le_csInf (hne (s+1))
    rintro y ⟨j,hj,rfl⟩
    exact hm s j (by omega)
  have hzero : m 0=0 := by
    have h₁ := hm 0 0 le_rfl
    have h₂ := hml 0
    rw [hf0] at h₁
    simpa using le_antisymm h₁ (by simpa using h₂)
  have hsplit (s : ℕ) : m (s+1)=m s ∨ m s=f s := by
    by_cases he : m (s+1)=m s
    · exact Or.inl he
    · right
      have hlt : m s<m (s+1) := lt_of_le_of_ne (hmono s) (Ne.symm he)
      apply le_antisymm (hm s s le_rfl)
      by_contra! hh
      have hbound : min (f s) (m (s+1))≤m s := by
        apply le_csInf (hne s)
        rintro y ⟨j,hj,rfl⟩
        by_cases hj' : j=s
        · subst j; exact min_le_left _ _
        · exact (min_le_right _ _).trans (hm (s+1) j (by omega))
      linarith [lt_min hh hlt]
  have hgood (s : ℕ) (he : m s=f s) : good s := by
    intro h
    rw [← he]
    exact hm s (s+h) (by omega)
  have hinc (s : ℕ) : m (s+1)-m s ≤ if good s then M else 0 := by
    rcases hsplit s with he | he
    · rw [he,sub_self]
      by_cases hg : good s <;> simp [hg,hM.le]
    · have hg := hgood s he
      simp only [hg,ite_true]
      rw [he]
      linarith [hm (s+1) (s+1) le_rfl,hstep s]
  have htel (N : ℕ) : (∑ s∈Finset.range N,(m (s+1)-m s))=m N := by
    induction N with
    | zero => simp [hzero]
    | succ N ih => rw [Finset.sum_range_succ,ih]; ring
  intro N
  have hs : m N≤∑ s∈Finset.range N,if good s then M else 0 := by
    rw [← htel N]
    exact Finset.sum_le_sum (fun s _=>hinc s)
  rw [← Finset.sum_filter] at hs
  simp only [Finset.sum_const,nsmul_eq_mul] at hs
  change δ/M * N≤(((Finset.range N).filter good).card:ℝ)
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hM).mpr ((hml N).trans hs)


set_option maxHeartbeats 1000000 in
theorem Conjectures.Collatz.MomentDenseDates : (by
  classical
  exact ∀ (C : ℕ → ℝ) (W : ℕ → ℕ → ℝ) (K : ℕ → ℕ → ℕ → ℝ)
      (L σ B : ℝ), 1 < L → C 0 = 1 → Monotone C → (∀ s j, C (s + j) ≤ C s * C j) →
      (∀ n, L ^ n ≤ C n) →
      Filter.Tendsto (fun n : ℕ => Real.log (C n) / (n : ℝ)) Filter.atTop (nhds (Real.log L)) →
      0 < σ → σ < 1 → 0 < B →
      (∀ h k : ℕ, 0 < h → k < 3 ^ h → 0 ≤ W h k ∧ W h k ≤ B * σ ^ h) →
      (∀ h : ℕ, 0 < h → (∑ k ∈ Finset.range (3 ^ h), W h k) ≤ C h - C (h - 1)) →
      (∀ s h k : ℕ, k < 3 ^ h → 0 ≤ K s h k ∧ K s h k ≤ 1) →
      (∀ s h : ℕ, 0 < h → C (s + h) - C (s + h - 1) ≤
        C s * ∑ k ∈ Finset.range (3 ^ h), W h k * K s h k) →
      (∀ s j h k : ℕ, j ≤ h → k < 3 ^ j → K s h (k * 3 ^ (h - j)) = K s j k) →
      ∀ (b : ℕ) (r : ℝ), 1 ≤ b → 1 < r → r < L / σ →
        ∃ δ : ℝ, 0 < δ ∧ ∃ H : ℕ, ∀ N : ℕ,
          δ * (N : ℝ) ≤ (((Finset.range N).filter (fun s =>
            ∀ h : ℕ, H ≤ h → r ^ h ≤ ∑ k ∈ Finset.range (3 ^ h), K s h k ^ b)).card : ℝ)) := by
  classical
  intro C W K L σ B hL hC0 hmono hsub hCl hlim hσ hσ1 hB hW hWC hK hrec hcompat b r hb hr hrL
  have hLp : 0<L := by linarith
  have hrp : 0<r := by linarith
  have hCp (n : ℕ) : 0<C n := (pow_pos hLp n).trans_le (hCl n)
  let l := Real.log L
  let q := -Real.log σ
  have hl : 0<l := Real.log_pos hL
  have hq : 0<q := neg_pos.mpr (Real.log_neg hσ hσ1)
  have hgap : 0<l+q-Real.log r := by
    have hh := Real.log_lt_log hrp hrL
    rw [Real.log_div hLp.ne' hσ.ne'] at hh
    dsimp [l,q]; linarith
  let D : ℝ := 1+3*(b:ℝ)+4*q/l
  have hD : 0<D := by dsimp [D]; positivity
  let ε := min (l/8) ((l+q-Real.log r)/(2*D))
  have hε : 0<ε := lt_min (by positivity) (div_pos hgap (by positivity))
  have hεl : ε≤l/8 := min_le_left _ _
  have hεD : ε*D≤(l+q-Real.log r)/2 := by
    have hh := (le_div_iff₀ (by positivity : 0<2*D)).mp (min_le_right (l/8) ((l+q-Real.log r)/(2*D)))
    linarith
  let t : ℝ := 1-4*ε/l
  have ht : 0<t := by
    dsimp [t]
    have : 4*ε/l≤1/2 := (div_le_iff₀ hl).mpr (by linarith)
    linarith
  have ht1 : t<1 := by dsimp [t]; linarith [div_pos (by positivity : 0<4*ε) hl]
  let a : ℝ := Real.exp (l-ε)
  let z : ℝ := Real.exp (-3*ε)
  have ha : 0<a := Real.exp_pos _
  have hz : 0<z := Real.exp_pos _
  have hlogA : Real.log a=l-ε := Real.log_exp _
  have hlogz : Real.log z= -3*ε := Real.log_exp _
  have hlogt : (l+ε)*t≤l-2*ε := by
    have heq : (l+ε)*t=l-3*ε-4*ε^2/l := by
      dsimp [t]; field_simp; ring
    rw [heq]
    have hne : 0≤4*ε^2/l := by positivity
    linarith
  have hgap' : Real.log r < l-ε-3*ε*(b:ℝ)+t*q := by
    have heq : l-ε-3*ε*(b:ℝ)+t*q=l+q-ε*D := by
      dsimp [t,D]; ring
    rw [heq]
    linarith
  let f (n : ℕ) := Real.log (C n) - (n:ℝ)*Real.log a
  have hf0 : f 0=0 := by simp [f,hC0]
  have hflo (n : ℕ) : ε*(n:ℝ)≤f n := by
    have hh := Real.log_le_log (pow_pos hLp n) (hCl n)
    rw [Real.log_pow] at hh
    dsimp [f,l] at *
    rw [hlogA]
    linarith
  let M := Real.log (C 1)-Real.log a
  have hM : 0<M := by
    have hh : ε ≤ Real.log (C 1)-Real.log a := by simpa [f] using hflo 1
    exact hε.trans_le hh
  have hfstep (n : ℕ) : f (n+1)≤f n+M := by
    have hh := Real.log_le_log (hCp (n+1)) (hsub n 1)
    rw [Real.log_mul (hCp n).ne' (hCp 1).ne'] at hh
    dsimp [f,M]
    push_cast
    linarith
  have hdense := dense_future_records f ε M hε hM hf0 hflo hfstep
  have hgrowth (s : ℕ) (hs : ∀ h : ℕ, f s≤f (s+h)) (h : ℕ) :
      C s*a^h≤C (s+h) := by
    apply (Real.log_le_log_iff (mul_pos (hCp s) (pow_pos ha h)) (hCp (s+h))).mp
    rw [Real.log_mul (hCp s).ne' (pow_pos ha h).ne',Real.log_pow]
    have he := hs h
    dsimp [f] at he
    push_cast at he
    linarith
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hlim).2 _ (show Real.log L<Real.log L+ε by linarith))
  have hupper (j : ℕ) (hj : N≤j) (hjpos : 0<j) : Real.log (C j)≤(l+ε)*(j:ℝ) := by
    have he := (div_lt_iff₀ (show (0:ℝ)<j by exact_mod_cast hjpos)).mp (hN j hj)
    exact (by dsimp [l]; linarith)
  obtain ⟨N1,hN1⟩ := exists_nat_gt ((max (N:ℝ) 1)/t)
  obtain ⟨N2,hN2⟩ := exists_nat_gt (Real.log 4/ε)
  let R := Real.exp (l-ε-3*ε*(b:ℝ)+t*q)
  have hRp : 0<R := Real.exp_pos _
  have hRr : r<R := by
    rw [← Real.exp_log hrp]
    exact Real.exp_lt_exp.mpr hgap'
  have hratio : 1<R/r := (one_lt_div hrp).mpr hRr
  have hexp (A : ℝ) (hA : 0<A) : ∃ J : ℕ, ∀ h : ℕ, J≤h →
      A*(h:ℝ)≤(R/r)^h := by
    let v := R/r
    have hv : 1<v := hratio
    obtain ⟨J0,hJ0⟩ := pow_unbounded_of_one_lt (3*A/(v-1)) hv
    refine ⟨2*J0+2,?_⟩
    intro h hh
    let k := h/2
    have hk : J0≤h-k := by dsimp [k]; omega
    have hkpos : 1≤k := by dsimp [k]; omega
    have hkbig : h≤3*k := by dsimp [k] at *; omega
    have hber : 1+(k:ℝ)*(v-1)≤v^k := by
      have he := one_add_mul_le_pow (show (-2:ℝ)≤v-1 by linarith) k
      convert he using 1; ring
    have hlarge : 3*A/(v-1)≤v^(h-k) := hJ0.le.trans (pow_le_pow_right₀ hv.le hk)
    have hA' : 3*A≤v^(h-k)*(v-1) := (div_le_iff₀ (by linarith : 0<v-1)).mp hlarge
    have hhR : (h:ℝ)≤3*(k:ℝ) := by exact_mod_cast hkbig
    change A*(h:ℝ)≤v^h
    calc
      _ ≤ A*(3*(k:ℝ)) := mul_le_mul_of_nonneg_left hhR hA.le
      _ = (3*A)*(k:ℝ) := by ring
      _ ≤ (v^(h-k)*(v-1))*(k:ℝ) := mul_le_mul_of_nonneg_right hA' (by positivity)
      _ = v^(h-k)*((k:ℝ)*(v-1)) := by ring
      _ ≤ v^(h-k)*v^k := mul_le_mul_of_nonneg_left (by linarith only [hber]) (by positivity)
      _ = v^h := by rw [← pow_add]; congr 1; dsimp [k]; omega
  obtain ⟨N3,hN3⟩ := hexp (2*B/σ) (by positivity)
  let H := max 1 (max N (max N1 (max N2 N3)))
  have hgood (s : ℕ) (hs : ∀ h : ℕ, f s≤f (s+h)) :
      ∀ h : ℕ, H≤h → r^h≤∑ k∈Finset.range (3^h),K s h k^b := by
    intro h hh
    have hp : 0<h := by dsimp [H] at hh; omega
    have hpR : (0:ℝ)<h := by exact_mod_cast hp
    have hNh : N≤h := by dsimp [H] at hh; omega
    have hN1h : N1≤h := by dsimp [H] at hh; omega
    have hN2h : N2≤h := by dsimp [H] at hh; omega
    have hN3h : N3≤h := by dsimp [H] at hh; omega
    let j := ⌊t*(h:ℝ)⌋₊
    have hjlo : max N 1≤j := by
      apply Nat.le_floor
      have hh' : ((N1:ℝ))≤h := by exact_mod_cast hN1h
      have hq' := (div_lt_iff₀ ht).mp (hN1.trans_le hh')
      push_cast
      exact (by linarith : max (N:ℝ) 1 ≤ t*(h:ℝ))
    have hjup : (j:ℝ)≤t*h := Nat.floor_le (by positivity)
    have hjlow : t*(h:ℝ)<(j:ℝ)+1 := Nat.lt_floor_add_one _
    have hjh : j≤h := by
      have he := mul_le_mul_of_nonneg_right ht1.le hpR.le
      norm_num at he
      exact_mod_cast hjup.trans he
    have hεh : Real.log 4≤ε*(h:ℝ) := by
      simpa [mul_comm] using (div_le_iff₀ hε).mp (hN2.le.trans (show (N2:ℝ)≤(h:ℝ) by exact_mod_cast hN2h))
    have hsmallj : C j≤a^h/4 := by
      apply (Real.log_le_log_iff (hCp j) (by positivity : 0<a^h/4)).mp
      rw [Real.log_div (pow_pos ha h).ne' (by norm_num : (4:ℝ)≠0),Real.log_pow,hlogA]
      have hu := hupper j ((le_max_left _ _).trans hjlo) (by omega)
      have he := mul_le_mul_of_nonneg_left hjup (show 0≤l+ε by positivity)
      have he' := mul_le_mul_of_nonneg_right hlogt hpR.le
      nlinarith only [hu,he,he',hεh]
    have hsmallh : z^h*C h≤a^h/4 := by
      apply (Real.log_le_log_iff (mul_pos (pow_pos hz h) (hCp h)) (by positivity : 0<a^h/4)).mp
      rw [Real.log_mul (pow_pos hz h).ne' (hCp h).ne',Real.log_pow,
        Real.log_div (pow_pos ha h).ne' (by norm_num : (4:ℝ)≠0),
        Real.log_pow,hlogz,hlogA]
      have hu := hupper h hNh hp
      linarith
    let I := Finset.range (h-j)
    let A := (Finset.range (3^h)).filter (fun k => z^h≤K s h k)
    have htel (n : ℕ) (f : ℕ→ℝ) (j : ℕ) :
        (∑ i∈Finset.range n,(f (j+i+1)-f (j+i)))=f (j+n)-f j := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ,ih,← Nat.add_assoc]; ring
    have htelC : (∑ i∈I,(C (s+(j+i+1))-C (s+(j+i))))=C (s+h)-C (s+j) := by
      have he := htel (h-j) (fun u=>C (s+u)) j
      rw [Nat.add_sub_of_le hjh] at he
      exact he
    have htelW : (∑ i∈I,(C (j+i+1)-C (j+i)))=C h-C j := by
      have he := htel (h-j) C j
      rw [Nat.add_sub_of_le hjh] at he
      exact he
    have hlayer (i : ℕ) (hi : i∈I) :
        (∑ k∈Finset.range (3^(j+i+1)),W (j+i+1) k*K s (j+i+1) k) ≤
          z^h*(C (j+i+1)-C (j+i)) + B*σ^j*(A.card:ℝ) := by
      let d := j+i+1
      have hd : 0<d := by dsimp [d]; omega
      have hdh : d≤h := by
        have hi' := Finset.mem_range.mp hi
        dsimp [I,d] at *
        omega
      let J := Finset.range (3^d)
      let U := J.filter (fun k=> z^h≤K s d k)
      let V := J.filter (fun k=> ¬ z^h≤K s d k)
      have hlow : (∑ k∈V,W d k*K s d k)≤z^h*(C d-C (d-1)) := by
        calc
          _ ≤ ∑ k∈V,W d k*z^h := by
            apply Finset.sum_le_sum
            intro k hk
            obtain ⟨hkJ,hkz⟩ := Finset.mem_filter.mp hk
            exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hkz))
              (hW d k hd (Finset.mem_range.mp hkJ)).1
          _ = z^h*(∑ k∈V,W d k) := by rw [← Finset.sum_mul]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun k hk _ => (hW d k hd (Finset.mem_range.mp hk)).1)).trans (hWC d hd)) (by positivity)
      have hinj : Function.Injective (fun k : ℕ => k*3^(h-d)) := fun x y he =>
        Nat.eq_of_mul_eq_mul_right (by positivity) he
      have him : U.image (fun k => k*3^(h-d))⊆A := by
        intro y hy
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hkJ,hkz⟩ := Finset.mem_filter.mp hk
        have hk' := Finset.mem_range.mp hkJ
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩
        · have hm := Nat.mul_lt_mul_of_pos_right hk' (show 0<3^(h-d) by positivity)
          rwa [← pow_add,Nat.add_sub_of_le hdh] at hm
        · rw [hcompat s d h k hdh hk']
          exact hkz
      have hcard : U.card≤A.card := by
        rw [← Finset.card_image_of_injective U hinj]
        exact Finset.card_le_card him
      have hhigh : (∑ k∈U,W d k*K s d k)≤B*σ^j*(A.card:ℝ) := by
        have hσpow : σ^d≤σ^j := pow_le_pow_of_le_one hσ.le hσ1.le (by dsimp [d]; omega)
        calc
          _ ≤ ∑ _k∈U,B*σ^j := by
            apply Finset.sum_le_sum
            intro k hk
            have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
            have hw := hW d k hd hk'
            have hK' := hK s d k hk'
            calc
              _ ≤ W d k*1 := mul_le_mul_of_nonneg_left hK'.2 hw.1
              _ ≤ B*σ^d := by simpa using hw.2
              _ ≤ _ := mul_le_mul_of_nonneg_left hσpow hB.le
          _ = B*σ^j*(U.card:ℝ) := by simp [mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
      have hp' := Finset.sum_filter_add_sum_filter_not J (fun k=>z^h≤K s d k) (fun k=>W d k*K s d k)
      change (∑ k∈U,W d k*K s d k)+(∑ k∈V,W d k*K s d k)=_ at hp'
      have hdsub : d-1=j+i := by dsimp [d]
      rw [hdsub] at hlow
      change (∑ k∈J,W d k*K s d k)≤z^h*(C d-C (j+i))+B*σ^j*(A.card:ℝ)
      linarith only [hlow,hhigh,hp']
    have hsumrec : C (s+h)-C (s+j)≤C s*(∑ i∈I,∑ k∈Finset.range (3^(j+i+1)),W (j+i+1) k*K s (j+i+1) k) := by
      rw [← htelC,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hh' := hrec s (j+i+1) (by omega)
      rw [show s+(j+i+1)-1=s+(j+i) by omega] at hh'
      exact hh'
    have hsumlayer : (∑ i∈I,∑ k∈Finset.range (3^(j+i+1)),W (j+i+1) k*K s (j+i+1) k)≤
        z^h*(C h-C j)+((h-j:ℕ):ℝ)*(B*σ^j*(A.card:ℝ)) := by
      calc
        _ ≤ ∑ i∈I,(z^h*(C (j+i+1)-C (j+i))+B*σ^j*(A.card:ℝ)) :=
          Finset.sum_le_sum fun i hi=>hlayer i hi
        _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,htelW]; simp [I]
    have hgrow := hgrowth s hs h
    have hsubj := hsub s j
    have hbound : (a^h-C j)≤(∑ i∈I,∑ k∈Finset.range (3^(j+i+1)),W (j+i+1) k*K s (j+i+1) k) := by
      have he := (show C s*(a^h-C j)≤C (s+h)-C (s+j) by rw [mul_sub]; linarith only [hgrow,hsubj])
      exact le_of_mul_le_mul_left (he.trans hsumrec) (hCp s)
    have hco : (a^h/2)≤(h:ℝ)*(B*σ^j*(A.card:ℝ)) := by
      have hdiff : z^h*C j≥0 := mul_nonneg (pow_nonneg hz.le _) (hCp j).le
      have hcast : ((h-j:ℕ):ℝ)≤h := by exact_mod_cast Nat.sub_le h j
      have hmul := mul_le_mul_of_nonneg_right hcast (show 0≤B*σ^j*(A.card:ℝ) by positivity)
      nlinarith only [hbound.trans hsumlayer,hsmallh,hsmallj,hdiff,hmul]
    have hsig : σ^j≤Real.exp ((t*h-1)*Real.log σ) := by
      apply (Real.log_le_log_iff (pow_pos hσ _) (Real.exp_pos _)).mp
      rw [Real.log_pow,Real.log_exp]
      have hlogneg := Real.log_neg hσ hσ1
      have he := mul_le_mul_of_nonpos_right (show t*h-1≤(j:ℝ) by linarith) hlogneg.le
      exact he
    have hα : Real.exp ((t*h-1)*Real.log σ) = Real.exp (t*h*Real.log σ)/σ := by
      rw [show (t*(h:ℝ)-1)*Real.log σ=t*h*Real.log σ-Real.log σ by ring,Real.exp_sub,Real.exp_log hσ]
    have hmoment : (A.card:ℝ)*(z^h)^b≤∑ k∈Finset.range (3^h),K s h k^b := by
      calc
        _ = ∑ _k∈A,(z^h)^b := by simp
        _ ≤ ∑ k∈A,K s h k^b := Finset.sum_le_sum fun k hk =>
          pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hk).2 _
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ =>
          pow_nonneg (hK s h k (Finset.mem_range.mp hk)).1 _
    have hRpow : R^h * Real.exp (t*h*Real.log σ)=a^h*(z^h)^b := by
      dsimp [R,a,z,q,l]
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    have hsig' : σ^j≤Real.exp (t*h*Real.log σ)/σ := by rwa [hα] at hsig
    have hcomp : R^h≤(2*B/σ)*(h:ℝ)*(∑ k∈Finset.range (3^h),K s h k^b) := by
      have hm := mul_le_mul_of_nonneg_right hco (show 0≤(z^h)^b by positivity)
      have hh' : a^h*(z^h)^b≤2*(h:ℝ)*B*σ^j*((A.card:ℝ)*(z^h)^b) := by nlinarith only [hm]
      have hA' : 2*(h:ℝ)*B*σ^j*((A.card:ℝ)*(z^h)^b)≤
          2*(h:ℝ)*B*σ^j*(∑ k∈Finset.range (3^h),K s h k^b) :=
        mul_le_mul_of_nonneg_left hmoment (by positivity)
      have hsum0 : 0≤∑ k∈Finset.range (3^h),K s h k^b := Finset.sum_nonneg fun k hk =>
        pow_nonneg (hK s h k (Finset.mem_range.mp hk)).1 _
      have hs' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsig' (show 0≤2*(h:ℝ)*B by positivity)) hsum0
      have he := hh'.trans (hA'.trans hs')
      rw [← hRpow] at he
      have he' : R^h*Real.exp (t*h*Real.log σ)≤
          ((2*B/σ)*(h:ℝ)*(∑ k∈Finset.range (3^h),K s h k^b))*Real.exp (t*h*Real.log σ) := by
        convert he using 1; ring
      exact le_of_mul_le_mul_right he' (Real.exp_pos _)
    have he := hN3 h hN3h
    have hq' : (2*B/σ)*(h:ℝ)*r^h≤R^h := by
      rw [div_pow] at he
      exact (le_div_iff₀ (pow_pos hrp h)).mp he
    exact le_of_mul_le_mul_left (hq'.trans hcomp) (by positivity)
  refine ⟨ε/M,div_pos hε hM,H,?_⟩
  intro N
  have hd := hdense N
  refine hd.trans ?_
  have hsubsets : (Finset.range N).filter (fun s=>∀ h : ℕ,f s≤f (s+h)) ⊆
      (Finset.range N).filter (fun s => ∀ h : ℕ, H ≤ h → r ^ h ≤ (∑ k ∈ Finset.range (3 ^ h), K s h k ^ b)) := by
    intro s hs
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,hgood s (Finset.mem_filter.mp hs).2⟩
  exact_mod_cast Finset.card_le_card hsubsets
