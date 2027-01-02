import Mathlib
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Defs
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.DBBound
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.DBCharge
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.LemmaQ
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.LemmaQ2
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeight
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeightDeriv
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeightHalf
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeightMid
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Compactness
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Compactness2
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Compactness3
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Assembly
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Assembly2

/-!
  Clean-room formalization of the sharp wetting law for hard-core chains
  with alternating heights (LUOLINGc325/EDGE-Public,
  papers/spherical-energy-and-magnetic-vortices/V08/paper.md, lines 3-321).
-/

private lemma geo_hard_junction_main :
    let h := GeoHardJunction.hVal
    let g := GeoHardJunction.gap
    let hard := GeoHardJunction.Hard
    let tail := GeoHardJunction.Tail
    let price := GeoHardJunction.Price
    let ds := GeoHardJunction.ds
    let sigma := GeoHardJunction.sigma
    let odd := GeoHardJunction.Odd
    let oddPrices := GeoHardJunction.oddPrices
    let pure := GeoHardJunction.Pure
    0 < sigma ∧ sigma < 42 / 1000 ∧ IsLeast ds sigma ∧
    (∀ x u, price x u sigma → tail x u (1 / 2) h 1 0 → ∀ i, 0 < u i) ∧
    IsGLB oddPrices (2 * sigma) ∧
    IsGLB {e : ℝ | ∃ x u, odd x u e ∧ pure x u} (2 * sigma) ∧
    (∀ x u e, odd x u e → 2 * sigma < e) ∧
    (∀ x u e, price x u e → tail x u (1 / 2) h (1 / 2) h →
      (∃ i, ((-1 : ℝ) ^ i * u i) * ((-1 : ℝ) ^ (i + 1) * u (i + 1)) ≥ 0) → 2 * sigma < e) ∧
    (∀ (x u : ℕ → ℤ → ℝ) (e : ℕ → ℝ), (∀ n, odd (x n) (u n) (e n)) →
      Filter.Tendsto e Filter.atTop (nhds (2 * sigma)) →
      ∀ m : ℕ, ∀ eta : ℝ, 0 < eta → ∀ᶠ n in Filter.atTop,
        ∃ a : ℤ, ∀ j : ℕ, j ≤ m → |u n (a + (j : ℤ))| < eta ∧
          |g (x n) (a + (j : ℤ)) - 1| < eta) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    let δ := GeoHardJunction.δ₀
    let cap := GeoHardJunction.cap
    let run := GeoHardJunction.run
    let rr := GeoHardJunction.rr
    (∀ x u, price x u sigma → tail x u (1 / 2) h 1 0 → ∀ j : ℤ,
      (∀ i : ℤ, i ≠ j → |x i - x j| + rr (u j) ≥ rr (u i) + 1 / 1000) ∧
      let z := fun i : ℤ => if i ≤ j then x i else x j + rr (u j) + (i - j : ℤ) - 1
      let v := fun i : ℤ => if i ≤ j then u i else 0
      ∃ e, price z v e ∧ sigma + u j ^ 2 / 100000 ≤ e) ∧
    (∃ a : ℝ, 0 < a ∧ ∀ D : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ x u e, odd x u e → cap u → e ≤ 2 * sigma + ε →
      ∃ i : ℤ, ∃ m : ℕ, D < m ∧ run u i m ∧ a ≤ u i ∧ u (i + m) ≤ -a) ∧
    let wing := GeoHardJunction.wing
    (∀ x u e, price x u e → cap u → (∃ l r : ℝ, |l| = h ∧ |r| = h ∧ tail x u (1 / 2) l (1 / 2) r) →
      ∀ m : ℕ, 1 ≤ m → run u 0 m → u 0 * u m ≤ 0 →
      let l := wing x u
      let t := wing (fun i => x m - x ((m : ℤ) - i)) (fun i => u ((m : ℤ) - i))
      let P := fun v : ℕ → ℝ => v 0 = u 0 ∧ v m = u m ∧ ∀ i, i ≤ m → |v i| ≤ δ
      let F := fun v : ℕ → ℝ => ∑ i ∈ Finset.range m,
        ((v i ^ 2 + v (i + 1) ^ 2) / 2 + (3 : ℝ) / 8 * (rr (v i + v (i + 1)) - 1))
      ∃ v, P v ∧ IsLeast {z : ℝ | ∃ y, P y ∧ F y = z} (F v) ∧
        IsLeast l (sInf l) ∧ IsLeast t (sInf t) ∧
        sInf l + sInf t + |u 0 * u m| / ((3 : ℝ) ^ m - (3 : ℝ) ^ (-(m : ℤ))) +
          c * (u 0 ^ 2 + u m ^ 2) * (3 : ℝ) ^ (-2 * (m : ℤ)) +
          (3 : ℝ) / 8 * (∑ i ∈ Finset.range m, (g x i - rr (u i + u ((i : ℤ) + 1)))) +
          c * (∑ i ∈ Finset.range m, (u i - v i) ^ 2) ≤ e) ∧
    let opt := GeoHardJunction.opt
    let mid := GeoHardJunction.mid
    let mark := GeoHardJunction.mark
    let costs := GeoHardJunction.costs
    let q := GeoHardJunction.qPow
    ∃ A : ℝ → ℝ, Continuous A ∧ StrictMono A ∧
    (∀ a : ℝ, A (-a) = -A a ∧ (|a| ≤ δ → |a| ≤ |A a| ∧ |A a - a| ≤ C * |a| ^ 3)) ∧
    (∃ a : ℝ, 0 < a ∧ (mark a).Nonempty) ∧
    (∀ x u, opt x u →
      let a := u 0
      0 < a ∧ ∀ i : ℕ,
        |u (i : ℤ) - A a * q i| ≤ C * a ^ 3 * (q i) ^ 3 ∧
        |g x (i : ℤ) - 1 + (8 : ℝ) / 9 * (A a * q i) ^ 2| ≤ C * a ^ 4 * (q i) ^ 4) ∧
    (∀ x u y v, opt x u → opt y v → ∀ m : ℕ, 1 ≤ m →
      let join := fun z w E => odd z w E ∧ cap w ∧ mid w m ∧
        ∀ i : ℤ, i ≤ 0 →
        z i = x i ∧ w i = u i ∧ z ((m : ℤ) - i) - z m = y 0 - y i ∧ w ((m : ℤ) - i) = -v i
      ∃ z w E, join z w E ∧ IsLeast {e : ℝ | ∃ z' w', join z' w' e} E ∧
        |E - 2 * sigma - A (u 0) * A (v 0) * q m| ≤ C * m * (q m) ^ 2 ∧
        0 ≤ (m : ℝ) - (z m - z 0) ∧ (m : ℝ) - (z m - z 0) ≤ C * (u 0 ^ 2 + v 0 ^ 2)) ∧
    (∀ a : ℝ, 0 < a → (mark a).Nonempty →
      IsCompact (mark a) ∧ ∃ b : ℝ, 0 < b ∧ IsLeast ((fun z => (A z) ^ 2) '' (mark a)) b ∧
      ∀ exactTail : Bool, (∀ᶠ m in Filter.atTop, (costs a m exactTail).Nonempty) ∧
        Filter.Tendsto (fun m : ℕ => (3 : ℝ) ^ m * (sInf (costs a m exactTail) - 2 * sigma)) Filter.atTop (nhds b)) := by
  open GeoHardJunction in
  refine ⟨sigma_pos, sigma_lt_042, ds_isLeast, fun x u hp ht => opt_u_pos hp ht,
    odd_glb, pure_odd_glb, fun x u e ho => odd_two_sigma_lt ho, ?_,
    fun x u e ho hlim m eta heta => wetting_window x u e ho hlim m eta heta,
    1 / 10, 10 ^ 7, by norm_num, by norm_num, ?_, run_lemma, ?_, ?_⟩
  · intro x u e hp ht ⟨i, hi⟩
    have hmul : u i * u (i + 1) ≤ 0 := by
      have h1 : ((-1 : ℝ) ^ i * u i) * ((-1 : ℝ) ^ (i + 1) * u (i + 1)) = -(u i * u (i + 1)) := by
        rw [zpow_neg_one_succ]
        calc _ = -(((-1 : ℝ) ^ i) ^ 2 * (u i * u (i + 1))) := by ring
          _ = -(u i * u (i + 1)) := by rw [zpow_neg_one_sq, one_mul]
      linarith
    exact two_sigma_lt_of_same_sign_edge hp ht (abs_of_pos hVal_pos) (abs_of_pos hVal_pos) ⟨i, hmul⟩
  · intro x u hp ht j
    have hcap : ∀ k, |u k| ≤ 614 / 1000 := fun k => by
      have h := opt_u_lt_sqrt hp ht k
      rw [abs_of_pos h.1]
      exact h.2.le.trans (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
    have hsig_le : sigma ≤ sigma + 1 / 1000 := by linarith
    have hmL := q3_left_margin hp ht (abs_of_pos hVal_pos) (Or.inl ⟨rfl, rfl⟩)
      (by simpa only [↓reduceIte] using hcap) (by simpa only [↓reduceIte] using hsig_le) j (Or.inl rfl)
    have hmR := q3_right_margin_ds_any hp ht (abs_of_pos hVal_pos) hcap hsig_le j
    refine ⟨fun i hij => ?_, ?_⟩
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h1 := hmL i hlt
        have h2 : |x i - x j| = x j - x i := by
          rw [abs_of_nonpos (by linarith [hard_mono hp.1 hlt.le])]; ring
        rw [h2]; linarith
      · have h1 := hmR i hgt
        have h2 : |x i - x j| = x i - x j := abs_of_nonneg (by linarith [hard_mono hp.1 hgt.le])
        rw [h2]; linarith
    · obtain ⟨_, _, hp_patch, hlb⟩ := cut_single_lb hp ht (abs_of_pos hVal_pos)
        (Or.inl ⟨rfl, rfl⟩) (fun k => (hcap k).trans (by norm_num)) j hmL
      have hpx : patchRX x j (rr (u j)) = fun i : ℤ => if i ≤ j then x i else x j + rr (u j) + (i - j : ℤ) - 1 := by
        funext i; unfold patchRX; split_ifs; rfl; push_cast; ring
      exact ⟨_, hpx ▸ hp_patch, hlb⟩
  · intro x u e hp hcap ⟨l, r, hl, hr, ht⟩ m hm hrun hsgn
    have hu14 := u14_decomp hp hcap hl hr ht hm hrun hsgn
    have h0_d1 : |u 0| ≤ δ₁ := (by simpa using hrun 0 (Nat.zero_le m) : |u 0| ≤ δ₀).trans δ₀_lt_δ₁.le
    have hm_d1 : |u (m : ℤ)| ≤ δ₁ := (by simpa using hrun m le_rfl : |u (m : ℤ)| ≤ δ₀).trans δ₀_lt_δ₁.le
    set fm := finMin (u 0) (u (m : ℤ)) m
    have hfm := finMin_spec hm h0_d1 hm_d1
    let v : ℕ → ℝ := fun i => if h : i ≤ m then fm ⟨i, by omega⟩ else 0
    have hv_P : v 0 = u 0 ∧ v m = u (m : ℤ) ∧ ∀ i, i ≤ m → |v i| ≤ δ₀ := by
      refine ⟨by dsimp [v]; exact hfm.1.1,
        by dsimp [v]; rw [dite_eq_left le_rfl]; exact hfm.1.2.1, fun i hi => ?_⟩
      dsimp [v]; rw [dite_eq_left hi]
      exact finMin_abs_le_delta0 hm (by simpa using hrun 0 (Nat.zero_le m)) (by simpa using hrun m le_rfl) ⟨i, by omega⟩
    let P := fun y : ℕ → ℝ => y 0 = u 0 ∧ y m = u (m : ℤ) ∧ ∀ i, i ≤ m → |y i| ≤ δ₀
    let F := fun y : ℕ → ℝ => ∑ i ∈ Finset.range m,
      ((y i ^ 2 + y (i + 1) ^ 2) / 2 + (3 : ℝ) / 8 * (rr (y i + y (i + 1)) - 1))
    have hF_eq : ∀ y : ℕ → ℝ, P y → F y = finF m (fun k => y k.val) := fun y _ => by
      dsimp [F]; unfold finF edgeL
      simp_rw [Fin.val_castSucc, Fin.val_succ]
      rw [Fin.sum_univ_eq_sum_range (fun i => (y i ^ 2 + y (i + 1) ^ 2) / 2 + (3 : ℝ) / 8 * (rr (y i + y (i + 1)) - 1)) m]
    refine ⟨v, hv_P, ⟨⟨v, hv_P, rfl⟩, fun z ⟨y, hy, hz⟩ => ?_⟩, hu14.1, hu14.2.1, ?_⟩
    · dsimp only
      rw [← hz]
      change F v ≤ F y
      rw [hF_eq y hy, hF_eq v hv_P]
      have heq_v : (fun k : Fin (m + 1) => v k.val) = fm := funext fun k => by dsimp [v]; rw [if_pos (by omega)]
      rw [heq_v]; exact hfm.2 ⟨hy.1, hy.2.1, fun k => (hy.2.2 k.val (by omega)).trans δ₀_lt_δ₁.le⟩
    · have hsum_eq : ∑ i ∈ Finset.range m, (u (i : ℤ) - v i) ^ 2 =
          ∑ i ∈ Finset.range m, (u (i : ℤ) - if h : i ≤ m then finMin (u 0) (u (m : ℤ)) m ⟨i, by omega⟩ else 0) ^ 2 := rfl
      rw [hsum_eq]; exact hu14.2.2
  · refine ⟨ampA, ampA_props.1, ampA_props.2.1,
      fun a => ⟨ampA_props.2.2.1 a, fun ha => ⟨(ampA_props.2.2.2 a ha).1,
        (ampA_props.2.2.2 a ha).2.trans (by nlinarith only [pow_nonneg (abs_nonneg a) 3])⟩⟩,
      ?_, ?_, ?_, ?_⟩
    · obtain ⟨a, ha, x, u, hopt, ha0⟩ := exists_mark_nonempty
      exact ⟨a, ha, u 0, ha0, x, u, hopt, rfl⟩
    · obtain ⟨C, _, hC_le, hC⟩ := opt_asymp
      intro x u ⟨hp, ht, hcap, hδ⟩
      obtain ⟨hpos, hbd⟩ := hC x u hp ht hcap hδ
      exact ⟨hpos, fun i => ⟨(hbd i).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (pow_nonneg hpos.le 3)) (pow_nonneg (qPow_pos i).le 3)),
        (hbd i).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (pow_nonneg hpos.le 4)) (pow_nonneg (qPow_pos i).le 4))⟩⟩
    · intro x u y v hx hy m hm
      obtain ⟨z, w, E, h1, h2, h3, h4, h5⟩ := join_upper_asymp x u y v hx hy hm
      exact ⟨z, w, E, h1, h2, h3, h4, h5.trans (by nlinarith only [sq_nonneg (u 0), sq_nonneg (v 0)])⟩
    · intro a ha hne
      exact sigma_alpha_limit ha hne

theorem Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw : (by
  classical
  exact (
let h:=Real.sqrt 3/4
 let g:=fun (x:ℤ→ℝ) i=>x (i+1)-x i
 let R:=fun (x u:ℤ→ℝ) i=>(3:ℝ)/8*(g x i-1)+(u i^2+u (i+1)^2)/2
 let hard:=fun (x u:ℤ→ℝ)=>
  (∀ i,0≤ g x i)∧(∃ M:ℝ,∀ i,|u i|≤M)∧
  ∀ i j,i≠j→1≤(x i-x j)^2+((-1:ℝ)^i*u i-(-1:ℝ)^j*u j)^2
 let tail:=fun (x u:ℤ→ℝ) (a b c d:ℝ)=>
  Summable (fun n:ℕ=>(g x (-(n:ℤ)-1)-a)^2+(u (-(n:ℤ)-1)-b)^2)∧
  Summable (fun n:ℕ=>(g x (n:ℤ)-c)^2+(u (n:ℤ)-d)^2)
 let price:=fun (x u:ℤ→ℝ) (e:ℝ)=>hard x u∧
  Filter.Tendsto (fun p:ℕ × ℕ=>
   (∑ i∈Finset.Ico (-(p.1:ℤ)) (p.2:ℤ),R x u i))
   (Filter.atTop:Filter (ℕ × ℕ)) (nhds e)
 let ds:={e:ℝ | ∃ x u,price x u e∧tail x u (1/2) h 1 0}
 let sigma:=sInf ds
 let odd:=fun (x u:ℤ→ℝ) e=>price x u e∧tail x u (1/2) h (1/2) (-h)
 let oddPrices:={e:ℝ | ∃ x u,odd x u e}
 let pure:=fun (x u:ℤ→ℝ)=>∃ K:ℕ,∀ i:ℤ,
  (i < -(K:ℤ)→ g x i=1/2∧u i=h)∧((K:ℤ) < i→ g x i=1/2∧u i= -h)
 0 < sigma∧sigma < 42/1000∧IsLeast ds sigma∧
 (∀ x u,price x u sigma→ tail x u (1/2) h 1 0→∀ i,0 < u i)∧
 IsGLB oddPrices (2*sigma)∧
 IsGLB {e:ℝ | ∃ x u,odd x u e∧pure x u} (2*sigma)∧
 (∀ x u e,odd x u e→2*sigma < e)∧
 (∀ x u e,price x u e→ tail x u (1/2) h (1/2) h→
   (∃ i,((-1:ℝ)^i*u i)*((-1:ℝ)^(i+1)*u (i+1))≥0)→2*sigma < e)∧
 (∀ (x u:ℕ→ℤ→ℝ) (e:ℕ→ℝ),(∀ n,odd (x n) (u n) (e n))→
  Filter.Tendsto e Filter.atTop (nhds (2*sigma))→
  ∀ m:ℕ,∀ eta:ℝ,0 < eta→∀ᶠ n in Filter.atTop,
   ∃ a:ℤ,∀ j:ℕ,j≤ m→|u n (a+(j:ℤ))| < eta∧
    |g (x n) (a+(j:ℤ))-1| < eta)∧
 ∃ c C:ℝ,0 < c∧0 < C∧
let δ:ℝ:=1/20
 let cap:=fun (u:ℤ→ℝ)=>∀ i,|u i|≤614/1000
 
let run:=fun (u:ℤ→ℝ) (i:ℤ) (n:ℕ)=>∀ k:ℕ,k≤ n→|u (i+k)|≤δ
 let rr:=fun a:ℝ=>Real.sqrt (1-a^2)
 (∀ x u,price x u sigma→ tail x u (1/2) h 1 0→∀ j:ℤ,
   (∀ i:ℤ,i≠j→|x i-x j| +rr (u j)≥ rr (u i)+1/1000)∧
   let z:=fun i:ℤ=>if i≤ j then x i else x j+rr (u j)+(i-j:ℤ)-1
   let v:=fun i:ℤ=>if i≤ j then u i else 0
   ∃ e,price z v e∧sigma+u j^2/100000≤ e)∧
 (∃ a:ℝ,0< a∧∀ D:ℕ,∃ ε:ℝ,0<ε∧∀ x u e,odd x u e→ cap u→ e≤2*sigma+ε→
   ∃ i:ℤ,∃ m:ℕ,D< m∧run u i m∧a≤ u i∧u (i+m)≤ -a)∧
 let wing:=fun (x u:ℤ→ℝ)=>{e:ℝ | ∃ z v,price z v e∧cap v∧
   (∃ r:ℝ,|r|=h∧tail z v (1/2) r 1 0)∧
   (∀ i:ℤ,i≤0→ z i=x i∧v i=u i)∧∀ i:ℕ,|v i|≤δ}
 (∀ x u e,price x u e→ cap u→(∃ l r:ℝ,|l|=h∧|r|=h∧tail x u (1/2) l (1/2) r)→
  ∀ m:ℕ,1≤ m→ run u 0 m→ u 0*u m≤0→
  let l:=wing x u
  let t:=wing (fun i=>x m-x ((m:ℤ)-i)) (fun i=>u ((m:ℤ)-i))
  let P:=fun v:ℕ→ℝ=>v 0=u 0∧v m=u m∧∀ i,i≤ m→|v i|≤δ
  let F:=fun v:ℕ→ℝ=>∑ i∈Finset.range m,
   ((v i^2+v (i+1)^2)/2+(3:ℝ)/8*(rr (v i+v (i+1))-1))
  ∃ v,P v∧IsLeast {z:ℝ | ∃ y,P y∧F y=z} (F v)∧
   IsLeast l (sInf l)∧IsLeast t (sInf t)∧
   sInf l+sInf t+ |u 0*u m|/((3:ℝ)^m-(3:ℝ)^(-(m:ℤ)))+
    c*(u 0^2+u m^2)*(3:ℝ)^(-2*(m:ℤ))+
    (3:ℝ)/8*(∑ i∈Finset.range m,(g x i-rr (u i+u ((i:ℤ)+1))))+
    c*(∑ i∈Finset.range m,(u i-v i)^2)≤ e)∧
 let opt:=fun x u=>price x u sigma∧tail x u (1/2) h 1 0∧cap u∧
  ∀ i:ℕ,|u (i:ℤ)|≤δ
 let mid:=fun (u:ℤ→ℝ) (m:ℕ)=>∀ j:ℕ,j≤ m→|u (j:ℤ)|≤δ
 let mark:=fun (a:ℝ)=>{b:ℝ | a≤ b∧∃ x u,opt x u∧u 0=b}
 let costs:=fun (a:ℝ) (m:ℕ) (final:Bool)=>{e:ℝ | ∃ x u,
  odd x u e∧cap u∧mid u m∧a≤ u 0∧u (m:ℤ)≤ -a∧(final=true→ pure x u)}
 let q:=fun i:ℕ=>(3:ℝ)^(-(i:ℤ))
 ∃ A:ℝ→ℝ,Continuous A∧StrictMono A∧
 (∀ a:ℝ,A (-a)= -A a∧(|a|≤δ→|a|≤|A a|∧|A a-a|≤C*|a|^3))∧
 (∃ a:ℝ,0 < a∧(mark a).Nonempty)∧
 (∀ x u,opt x u→
   let a:=u 0
   0 < a∧∀ i:ℕ,
    |u (i:ℤ)-A a*q i|≤C*a^3*(q i)^3∧
    |g x (i:ℤ)-1+(8:ℝ)/9*(A a*q i)^2|≤C*a^4*(q i)^4)∧
 (∀ x u y v,opt x u→ opt y v→∀ m:ℕ,1≤ m→
   let join:=fun z w E=>odd z w E∧cap w∧mid w m∧
    ∀ i:ℤ,i≤0→
    z i=x i∧w i=u i∧z ((m:ℤ)-i)-z m=y 0-y i∧w ((m:ℤ)-i)= -v i
   ∃ z w E,join z w E∧IsLeast {e:ℝ | ∃ z' w',join z' w' e} E∧
    |E-2*sigma-A (u 0)*A (v 0)*q m|≤C*m*(q m)^2∧
    0≤(m:ℝ)-(z m-z 0)∧(m:ℝ)-(z m-z 0)≤C*(u 0^2+v 0^2))∧
 (∀ a:ℝ,0 < a→(mark a).Nonempty→
   IsCompact (mark a)∧∃ b:ℝ,0 < b∧IsLeast ((fun z=>(A z)^2) '' (mark a)) b∧
   ∀ exactTail:Bool,(∀ᶠ m in Filter.atTop,(costs a m exactTail).Nonempty)∧
    Filter.Tendsto (fun m:ℕ=>3^m*(sInf (costs a m exactTail)-2*sigma)) Filter.atTop (nhds b)))) := by
  exact geo_hard_junction_main
