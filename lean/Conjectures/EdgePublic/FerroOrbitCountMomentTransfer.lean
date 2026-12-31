import Mathlib

open MeasureTheory

set_option maxHeartbeats 3600000 in
theorem Conjectures.EdgePublic.FerroOrbitCountMomentTransfer : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)
∀ β : ℝ, 0 < β →

let Z := Fin 3 → ℤ
let modL := fun (l : ℕ) (x : Z) (i : Fin 3) => (x i : ZMod (l+3))
let same := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x y : X l) => ∃ j : ℕ, (σ^j) x = y
let rad := fun x : Z => Real.sqrt (∑ i, (x i:ℝ)^2)

∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
 (π : Ω → Equiv.Perm Z), (∀ x y, MeasurableSet {ω | π ω x = y}) →
 (∀ (B : Finset Z) (f : Z → Z), Filter.Tendsto (fun l => av l β 0
  (fun σ => if ∀ x ∈ B, σ (modL l x) = modL l (f x) then 1 else 0))
  Filter.atTop (nhds (μ {ω | ∀ x ∈ B, π ω x = f x}).toReal)) →
let H := {ω | ∀ j : ℕ, 0 < j → (π ω^j) 0 ≠ 0}
let Xn := fun (ω : Ω) (j : ℕ) => (π ω^j) 0

let infi := fun ω x => ∀ j : ℕ, 0 < j → (π ω^j) x ≠ x
let hit := fun ω x y => ∃ j : ℤ, (π ω^j) x = y
let box := fun R : ℕ => (Finset.univ : Finset (Fin 3 → Fin (R+1))).image
 (fun x i => ((x i).val:ℤ))
let occ := fun R ω x => (((box R).filter (hit ω x)).card:ℝ)

let M := fun ω x (n : ℕ) => sSup {r : ℝ | ∃ j ≤ n, rad ((π ω^j) x-x) = r}
(∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 < C ∧ ∀ x : Z, ∀ n : ℕ, 1 ≤ n →
 MeasureTheory.Integrable (fun ω => M ω x n^s) μ ∧ (∫ ω, M ω x n^s ∂μ) ≤ C*(n:ℝ)^(s/2)) →
let count := fun R ω => ∑ x ∈ box R, if infi ω x then 1/occ R ω x else 0
∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
 (∫ ω, (count R ω/(R:ℝ))^p ∂μ) ≤ C)) := by
  classical
  intro X E V tip net len wt tot av β hβ Z modL same rad Ω inst μ prob π hπ hav H Xn infi hit box occ M hM count p hp
  let s := 3*p+5
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨C,hC,hMom⟩ := hM s hs
  let a := fun i : ℕ => 1 / ((i:ℝ)+1)^2
  have ha : Summable a := by
    simpa [a] using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  let D := (27648:ℝ)^p
  refine ⟨D*(1 + 729*C*∑' i, a i), ?_, ?_⟩
  · have : 0 ≤ ∑' i, a i := tsum_nonneg fun i => by dsimp [a]; positivity
    dsimp [D]
    positivity
  intro R hR
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  let K := fun k : ℕ => Fintype.piFinset (fun _ : Fin 3 =>
    Finset.Icc (-((k*R:ℕ):ℤ)) ((k*R:ℕ):ℤ))
  have hK (k : ℕ) (hk : 1 ≤ k) : (K k).card ≤ (3*k*R)^3 := by
    simp only [K,Fintype.card_piFinset,Int.card_Icc,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    gcongr
    have : 1 ≤ k*R := by exact le_mul_of_one_le_of_le hk hR
    rw [mul_assoc]
    omega
  let F := fun (i : ℕ) (y : Z) (ω : Ω) => M ω y (R^2)^s / (((i:ℝ)+1)^5 * (R:ℝ)^s)
  have hf (i : ℕ) (y : Z) (ω : Ω) : 0 ≤ F i y ω := by
    have hh : 0 ≤ M ω y (R^2) := by
      have hb : BddAbove {r : ℝ | ∃ j ≤ R^2, rad ((π ω^j) y-y) = r} :=
        ((Set.finite_Iic (R^2)).image (fun j => rad ((π ω^j) y-y))).bddAbove
      exact le_csSup hb ⟨0,by omega,by simp [rad,Z]⟩
    dsimp [F]
    positivity
  have hMom' (y : Z) := hMom y (R^2) (by exact one_le_pow₀ hR)
  have hfi (i : ℕ) (y : Z) : Integrable (F i y) μ := (hMom' y).1.div_const _
  let G := fun (i : ℕ) (ω : Ω) => (∑ y ∈ K (3*(i+1)), F i y ω)/(R:ℝ)^3
  have hg (i : ℕ) (ω : Ω) : 0 ≤ G i ω :=
    div_nonneg (Finset.sum_nonneg fun _ _ => hf _ _ _) (by positivity)
  have hgi (i : ℕ) : Integrable (G i) μ :=
    (integrable_finsetSum _ (fun y _ => hfi i y)).div_const _
  have hge (i : ℕ) : (∫ ω, G i ω ∂μ) ≤ 729*C*a i := by
    unfold G
    rw [integral_div, integral_finsetSum _ (fun y _ => hfi i y)]
    have hx : ((K (3*(i+1))).card:ℝ) ≤ (9*((i:ℝ)+1)*R)^3 := by
      have hh := hK (3*(i+1)) (by omega)
      have he : 3*(3*(i+1))*R ≤ 9*(i+1)*R := Nat.mul_le_mul_right R (by omega)
      exact_mod_cast hh.trans (Nat.pow_le_pow_left he 3)
    calc
      _ ≤ (∑ _y ∈ K (3*(i+1)), C/((i:ℝ)+1)^5)/(R:ℝ)^3 := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (by positivity)
        unfold F
        rw [integral_div]
        refine (div_le_div_of_nonneg_right (hMom' y).2 (by positivity)).trans ?_
        rw [Nat.cast_pow, ← Real.rpow_natCast_mul hr.le]
        norm_num
        rw [show (2:ℝ)*(s/2)=s by ring]
        exact le_of_eq (by field_simp)
      _ ≤ (9*((i:ℝ)+1)*R)^3 * (C/((i:ℝ)+1)^5)/(R:ℝ)^3 := by
        rw [Finset.sum_const,nsmul_eq_mul]
        gcongr
      _ = _ := by dsimp [a]; field_simp; ring
  let L := fun n : ℕ => fun ω => D*(1+∑ i ∈ Finset.range n, G i ω)
  have hD : 0 < D := by dsimp [D]; positivity
  have hl (n : ℕ) : Integrable (L n) μ :=
    ((integrable_const _).add (integrable_finsetSum _ (fun i _ => hgi i))).const_mul D
  have hl0 (n : ℕ) (ω : Ω) : 0 ≤ L n ω := mul_nonneg hD.le
    (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hg i ω))
  have hlt (n : ℕ) : (∫ ω, L n ω ∂μ) ≤ D*(1+729*C*∑' i, a i) := by
    unfold L
    rw [integral_const_mul, integral_add (integrable_const _) (integrable_finsetSum _ (fun i _ => hgi i)),
        integral_finsetSum _ (fun i _ => hgi i), integral_const]
    simp only [probReal_univ,one_smul]
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply add_le_add_right
    refine (Finset.sum_le_sum fun i _ => hge i).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ha.sum_le_tsum _ fun i _ => by dsimp [a]; positivity) (by positivity)
  have hc0 (ω : Ω) : 0 ≤ count R ω := by
    refine Finset.sum_nonneg fun x _ => ?_
    dsimp only [occ]
    split <;> positivity
  suffices hb : ∀ ω, ∃ n : ℕ, (count R ω / (R:ℝ))^p ≤ L n ω by
    by_cases hi : Integrable (fun ω => (count R ω / (R:ℝ))^p) μ
    · apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ D*(1+729*C*∑' i, a i) from
        (integral_nonneg (hl0 0)).trans (hlt 0))).mp
      rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun ω =>
        Real.rpow_nonneg (div_nonneg (hc0 ω) hr.le) _)]
      let Q := fun n ω => ENNReal.ofReal (L n ω)
      have hq (ω : Ω) : Monotone fun n => Q n ω := by
        intro n m hnm
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) fun i _ _ => hg i ω)) hD.le
      refine le_trans (lintegral_mono (g := fun ω => ⨆ n, Q n ω) fun ω => ?_) ?_
      · obtain ⟨n,hn⟩ := hb ω
        exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal hn)
      rw [lintegral_iSup' (fun n => (hl n).aemeasurable.ennreal_ofReal) (Filter.Eventually.of_forall hq)]
      refine iSup_le fun n => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hl n) (Filter.Eventually.of_forall (hl0 n))]
      exact ENNReal.ofReal_le_ofReal (hlt n)
    · rw [integral_undef hi]
      exact (integral_nonneg (hl0 0)).trans (hlt 0)
  intro ω
  let u := fun (x : Z) (j : ℕ) => ((π ω ^ j)⁻¹) x
  let U := fun x => (Finset.range (R^2)).image (u x)
  let T := (box R).biUnion U
  have hsym (x y : Z) (h : hit ω x y) : hit ω y x := by
    obtain ⟨j,rfl⟩ := h
    exact ⟨-j, by rw [zpow_neg]; rw [← Equiv.Perm.mul_apply,inv_mul_cancel]; rfl⟩
  have htrans (x y z : Z) (h : hit ω x y) (h' : hit ω y z) : hit ω x z := by
    obtain ⟨j,rfl⟩ := h
    obtain ⟨k,rfl⟩ := h'
    exact ⟨k+j, by rw [zpow_add]; rfl⟩
  have hct : count R ω * (R:ℝ)^2 ≤ T.card := by
    let w := fun x y => if hit ω y x then 1/occ R ω y else 0
    calc
      _ ≤ ∑ x ∈ box R, ∑ y ∈ T, w x y := by
        unfold count
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun x hx => ?_
        have hw (y : Z) : 0 ≤ w x y := by dsimp [w,occ]; split <;> positivity
        split
        · rename_i hx'
          have hinj : Function.Injective (u x) := by
            have hle (i j : ℕ) (he : u x i = u x j) : j ≤ i := by
              by_contra! h
              apply hx' (j-i) (by omega)
              have he' := congrArg (π ω ^ j) he
              dsimp only [u] at he'
              rw [← Equiv.Perm.mul_apply, ← pow_sub _ (by omega), ← Equiv.Perm.mul_apply, mul_inv_cancel] at he'
              exact he'
            exact fun i j h => le_antisymm (hle j i h.symm) (hle i j h)
          have hu : (U x).card = R^2 := by rw [show U x = _ from rfl,Finset.card_image_of_injective _ hinj,Finset.card_range]
          refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
            (show U x ⊆ T from Finset.subset_biUnion_of_mem U hx) (fun y _ _ => hw y))
          calc
            _ = ∑ _y ∈ U x, 1/occ R ω x := by rw [Finset.sum_const,nsmul_eq_mul,hu,Nat.cast_pow,mul_comm]
            _ = ∑ y ∈ U x, w x y := by
              apply Finset.sum_congr rfl
              intro y hy
              obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
              have hv : hit ω (u x j) x := ⟨j, by rw [zpow_natCast]; rw [← Equiv.Perm.mul_apply,mul_inv_cancel]; rfl⟩
              unfold w; rw [if_pos hv]
              have he : hit ω x = hit ω (u x j) := funext fun z =>
                propext ⟨htrans _ _ _ hv, htrans _ _ _ (hsym _ _ hv)⟩
              unfold occ
              simp only [he]
            _ ≤ _ := le_rfl
        · rw [zero_mul]
          exact Finset.sum_nonneg fun y _ => hw y
      _ ≤ ∑ _y ∈ T, (1:ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun y _ => ?_
        unfold w
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        unfold occ
        rw [← mul_div_assoc,mul_one]
        exact div_self_le_one _
      _ = _ := by simp
  have hex : ∃ t : ℕ, T.card ≤ 2*(12*(t+1)*R)^3 := by
    refine ⟨T.card,?_⟩
    have ht : T.card ≤ 12*(T.card+1)*R := by
      exact le_trans (by omega : T.card ≤ 12*(T.card+1)) (Nat.le_mul_of_pos_right _ hR)
    exact (ht.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)).trans (Nat.le_mul_of_pos_left _ (by decide))
  let t := Nat.find hex
  have htop : count R ω / R ≤ 3456*((t:ℝ)+1)^3 := by
    have hh : (T.card:ℝ) ≤ 2*(12*((t:ℝ)+1)*R)^3 := by exact_mod_cast Nat.find_spec hex
    apply (div_le_iff₀ hr).mpr
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    exact (hct.trans hh).trans (le_of_eq (by ring))
  by_cases ht : t = 0
  · refine ⟨0,?_⟩
    apply (Real.rpow_le_rpow (div_nonneg (hc0 ω) hr.le) (htop.trans (by rw [ht]; norm_num : 3456*((t:ℝ)+1)^3 ≤ 27648)) hp.le).trans
    simp [L,D]
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hcost : (count R ω / R)^p ≤ D*(t:ℝ)^(3*p) := by
    have hh : count R ω / R ≤ 27648*(t:ℝ)^3 := by
      calc
        _ ≤ 3456*((t:ℝ)+1)^3 := htop
        _ ≤ 3456*(2*(t:ℝ))^3 := by gcongr; linarith
        _ = _ := by ring
    refine (Real.rpow_le_rpow (div_nonneg (hc0 ω) hr.le) hh hp.le).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul (by positivity : 0 ≤ (t:ℝ))]
    norm_num [D]
  let P := T \ K (3*t+1)
  have hlarge : R^3 ≤ P.card := by
    have hsmall := Nat.find_min hex (show t-1 < Nat.find hex from Nat.sub_lt (by omega : 0<t) (by decide))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hsmall
    have ha' := hK (3*t+1) (by omega)
    have hb : (3*(3*t+1)*R)^3 ≤ (12*t*R)^3 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
    have hc : R^3 ≤ (12*t*R)^3 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) _
    exact le_trans (by omega : R^3 ≤ T.card - (K (3*t+1)).card) (Finset.le_card_sdiff _ _)
  have hkm {i j : ℕ} (hij : i ≤ j) : K i ⊆ K j := by
    intro y hy
    refine Fintype.mem_piFinset.mpr fun b => ?_
    have hh := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy b)
    have hij' := Nat.mul_le_mul_right R hij
    exact Finset.mem_Icc.mpr (by omega)
  have hshell (y : Z) (hy : y ∈ P) :
      ∃ i : ℕ, y ∈ K (3*(i+1)) ∧ (t:ℝ)^(3*p) ≤ F i y ω := by
    obtain ⟨hyT,hyK⟩ := Finset.mem_sdiff.mp hy
    have he : ∃ i : ℕ, y ∈ K (3*(i+1)) := by
      let m := Finset.univ.sup (fun b => (y b).natAbs)
      refine ⟨m,Fintype.mem_piFinset.mpr fun b => Finset.mem_Icc.mpr ?_⟩
      have hh : (y b).natAbs ≤ m := Finset.le_sup (f := fun b => (y b).natAbs) (Finset.mem_univ b)
      have hhh := Nat.le_mul_of_pos_right (3*(m+1)) hR
      omega
    let i := Nat.find he
    have hiy : y ∈ K (3*(i+1)) := Nat.find_spec he
    have hti : t ≤ i+1 := by
      by_contra! h
      exact hyK (hkm (by omega : 3*(i+1) ≤ 3*t+1) hiy)
    have hnot : y ∉ K (i+2) := by
      by_cases hi : i = 0
      · exact fun hy' => hyK (hkm (by omega : i+2 ≤ 3*t+1) hy')
      have hh := Nat.find_min he (show i-1 < Nat.find he from Nat.sub_lt (by omega : 0 < i) (by decide))
      exact fun hv => hh (hkm (by omega : i+2 ≤ 3*(i-1+1)) hv)
    have hnot' : ¬ ∀ b, -(((i+2)*R:ℕ):ℤ) ≤ y b ∧ y b ≤ (((i+2)*R:ℕ):ℤ) :=
      fun h => hnot (Fintype.mem_piFinset.mpr fun b => Finset.mem_Icc.mpr (h b))
    obtain ⟨b,hb⟩ := not_forall.mp hnot'
    obtain ⟨x,hx,hyx⟩ := Finset.mem_biUnion.mp hyT
    obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hyx
    have hxy : (π ω ^ j) y = x := by rw [← heq]; dsimp only [u]; rw [← Equiv.Perm.mul_apply,mul_inv_cancel]; rfl
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    have hd : ((i:ℝ)+1)*R ≤ M ω y (R^2) := by
      have hbdd : BddAbove {r : ℝ | ∃ j ≤ R^2, rad ((π ω^j) y-y) = r} :=
        ((Set.finite_Iic (R^2)).image (fun j => rad ((π ω^j) y-y))).bddAbove
      refine le_trans ?_ (le_csSup hbdd ⟨j,(Finset.mem_range.mp hj).le,rfl⟩)
      rw [hxy]
      let z : Z := (fun a => ((v a).val:ℤ)) - y
      have hvb := (v b).isLt
      have hh : (((i:ℤ)+1)*R) ≤ |z b| := by
        change (((i:ℤ)+1)*R) ≤ |((v b).val:ℤ) - y b|
        rw [le_abs]
        push_cast at hb
        rw [add_mul] at hb ⊢
        rw [one_mul]
        omega
      have hhr : ((i:ℝ)+1)*R ≤ |(z b:ℝ)| := by exact_mod_cast hh
      refine hhr.trans ?_
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun a => (z a:ℝ)^2)
        (fun a _ => sq_nonneg _) (Finset.mem_univ b))
    refine ⟨i,hiy,?_⟩
    dsimp only [F]
    apply (le_div_iff₀ (by positivity)).mpr
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hd hs.le)
    rw [Real.mul_rpow (by positivity) hr.le]
    have hti' : (t:ℝ) ≤ i+1 := by exact_mod_cast hti
    calc
      _ ≤ ((i:ℝ)+1)^(3*p)*(((i:ℝ)+1)^5 * (R:ℝ)^s) := by gcongr
      _ = _ := by
        rw [← mul_assoc,show s=3*p+5 by rfl,Real.rpow_add (by positivity : 0 < (i:ℝ)+1)]
        norm_num
  choose! j hj using hshell
  let n := P.sup j + 1
  refine ⟨n,hcost.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hD.le
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  unfold G
  rw [← Finset.sum_div]
  apply (le_div_iff₀ (by positivity : 0 < (R:ℝ)^3)).mpr
  let B := fun y i => if y ∈ K (3*(i+1)) then F i y ω else 0
  calc
    _ ≤ (t:ℝ)^(3*p)*(P.card:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hlarge) (by positivity)
    _ = ∑ _y ∈ P, (t:ℝ)^(3*p) := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ y ∈ P, ∑ i ∈ Finset.range n, B y i := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hjn : j y ∈ Finset.range n := Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hy))
      refine le_trans ?_ (Finset.single_le_sum (f := B y) (fun i _ => ?_) hjn)
      · rw [show B y (j y) = F (j y) y ω from if_pos (hj y hy).1]
        exact (hj y hy).2
      · dsimp only [B]; split
        · exact hf _ _ _
        · exact le_rfl
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold B
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hy => (Finset.mem_filter.mp hy).2)
        (fun _ _ _ => hf _ _ _)
