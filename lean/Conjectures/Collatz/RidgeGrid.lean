import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


namespace EsythiumRidgeGrid
private def step (n : ℕ) : ℕ := if n % 2=0 then n/2 else (3*n+1)/2
private def run (i x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ z => step z) i
private def oddDays (i x : ℕ) : Finset ℕ := (Finset.range i).filter (fun j => run j x % 2=1)
private def rank (i x : ℕ) : ℕ := (oddDays i x).card
private noncomputable def alpha : ℝ := Real.log 3/Real.log 2
private noncomputable def lheight (n : ℕ) : ℝ := Real.log (n:ℝ)/Real.log 2
private noncomputable def err (i x : ℕ) : ℝ :=
  lheight (run i x)-lheight x-alpha*(rank i x)+(i:ℝ)

private theorem step_pos {x : ℕ} (hx : 0<x) : 0<step x := by
  unfold step
  split <;> omega
private theorem run_pos {x : ℕ} (hx : 0<x) (i : ℕ) : 0<run i x := by
  induction i with
  | zero => exact hx
  | succ i ih => exact step_pos ih
private theorem rank_zero (x : ℕ) : rank 0 x = 0 := by simp [rank,oddDays]
private theorem rank_succ (i x : ℕ) : rank (i+1) x =
    rank i x+(if run i x % 2=1 then 1 else 0) := by
  have hm : i∉oddDays i x := by simp [oddDays]
  unfold rank oddDays at *
  rw [Finset.range_add_one,Finset.filter_insert]
  split <;> simp [*,Finset.card_insert_of_notMem]
private theorem rank_mono (x : ℕ) : Monotone (fun i => rank i x) :=
  monotone_nat_of_le_succ fun i => by rw [rank_succ]; omega
private theorem rank_strict {i j x : ℕ} (hi : run i x % 2=1) (hij : i<j) :
    rank i x < rank j x := by
  have hm := rank_mono x (show i+1≤j by omega)
  have he := rank_succ i x
  rw [ite_eq_left hi] at he
  change rank (i+1) x≤rank j x at hm
  omega

private theorem height_step {n : ℕ} (hp : 0<n) :
    lheight n+(if n % 2=1 then alpha else 0) ≤ lheight (step n)+1 := by
  have h2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have sn : 0<(step n:ℝ) := by exact_mod_cast step_pos hp
  have hn : 0<(n:ℝ) := by exact_mod_cast hp
  by_cases ho : n % 2=1
  · have eqn : 2*step n=3*n+1 := by unfold step; split <;> omega
    have ee : (2:ℝ)*(step n:ℝ)=3*n+1 := by exact_mod_cast eqn
    have hh : Real.log (n:ℝ)+Real.log 3 ≤ Real.log (step n:ℝ)+Real.log 2 := by
      rw [←Real.log_mul hn.ne' (by norm_num), ←Real.log_mul sn.ne' (by norm_num)]
      apply Real.log_le_log (by positivity)
      linarith
    have hl := div_le_div_of_nonneg_right hh h2.le
    simpa [lheight,alpha,add_div,ho,h2.ne'] using hl
  · have eqn : 2*step n=n := by unfold step; split <;> omega
    have ee : (2:ℝ)*(step n:ℝ)=n := by exact_mod_cast eqn
    have hh : Real.log (n:ℝ) = Real.log (step n:ℝ)+Real.log 2 := by
      rw [←Real.log_mul sn.ne' (by norm_num)]
      congr 1
      linarith
    have hl := congrArg (fun z : ℝ => z/Real.log 2) hh
    simpa [lheight,add_div,ho,h2.ne'] using hl.le

private theorem err_mono {x : ℕ} (hx : 0<x) : Monotone (fun i => err i x) := by
  apply monotone_nat_of_le_succ
  intro i
  have h := height_step (run_pos hx i)
  unfold err
  rw [rank_succ]
  change _ ≤ lheight (step (run i x)) - lheight x - alpha*((rank i x+(if run i x % 2=1 then 1 else 0):ℕ):ℝ) + ((i+1:ℕ):ℝ)
  by_cases hh : run i x % 2=1
  · simp only [ite_eq_left hh,Nat.cast_add,Nat.cast_one] at *
    linarith
  · simp only [ite_eq_right hh,Nat.cast_add,Nat.cast_one,add_zero] at *
    linarith
private theorem err_zero (x : ℕ) : err 0 x=0 := by simp [err,rank_zero,run]

private theorem card_integer_image {S : Finset ℕ} (F : ℕ → ℤ) (hi : Set.InjOn F (S:Set ℕ))
    (B : ℝ) (hB : 0≤B) (width : ∀ i∈S,∀ j∈S,(F i:ℝ)-(F j:ℝ)≤B) :
    (S.card:ℝ) ≤ B+1 := by
  classical
  by_cases he : S.Nonempty
  · let I := S.image F
    have hn : I.Nonempty := he.image F
    let l := I.min' hn
    let r := I.max' hn
    have hl : l∈I := I.min'_mem hn
    have hr : r∈I := I.max'_mem hn
    have hlr : l≤r := I.min'_le r hr
    obtain ⟨i,him,hei⟩ := Finset.mem_image.mp hr
    obtain ⟨j,hjm,hej⟩ := Finset.mem_image.mp hl
    have hspread := width i him j hjm
    rw [hei,hej] at hspread
    have hsub : I ⊆ Finset.Icc l r := fun z hz => Finset.mem_Icc.mpr ⟨I.min'_le z hz,I.le_max' z hz⟩
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Icc] at hcard
    have hi' : I.card=S.card := Finset.card_image_of_injOn hi
    rw [hi'] at hcard
    have hz : 0≤r+1-l := by omega
    have hzi : (S.card:ℤ) ≤ r+1-l := by
      rw [←Int.toNat_of_nonneg hz]
      exact_mod_cast hcard
    have hreal : (S.card:ℝ) ≤ (r:ℝ)+1-(l:ℝ) := by exact_mod_cast hzi
    linarith
  · have hS := Finset.not_nonempty_iff_eq_empty.mp he
    simp [hS]; linarith

private def tag (p k i j : ℕ) : ℤ := (p:ℤ)*j-(k:ℤ)*i
private def label (p k g i j : ℕ) : ℤ := tag p k i j*g + (j/k:ℕ)

private theorem label_inj {p k g i i' r r' : ℕ} (hk : 0<k) (hg : 0<g)
    (hp : p.Coprime k) (hr : r<g*k) (hr' : r'<g*k)
    (he : label p k g i r = label p k g i' r') : r=r' := by
  have hq : r/k<g := (Nat.div_lt_iff_lt_mul hk).mpr hr
  have hq' : r'/k<g := (Nat.div_lt_iff_lt_mul hk).mpr hr'
  have hmod := congrArg (fun z : ℤ => z % (g:ℤ)) he
  have hqi : (r/k:ℕ) = r'/k := by
    simp [label,Int.add_emod] at hmod
    have hn : r/k % g=r'/k % g := by exact_mod_cast hmod
    simpa [Nat.mod_eq_of_lt hq,Nat.mod_eq_of_lt hq'] using hn
  have ht : tag p k i r = tag p k i' r' := by
    apply mul_right_cancel₀ (show (g:ℤ)≠0 by exact_mod_cast Nat.ne_of_gt hg)
    unfold label at he
    rw [hqi] at he
    exact add_right_cancel he
  have eqn : p*r+k*i' = p*r'+k*i := by
    have zz : (p:ℤ)*r+k*i'=(p:ℤ)*r'+k*i := by unfold tag at ht; linarith
    exact_mod_cast zz
  have hm : p*r ≡ p*r' [MOD k] := by
    have hpz := congrArg (fun z : ℕ => z % k) eqn
    simpa [Nat.ModEq,Nat.add_mod] using hpz
  have modsame := Nat.ModEq.cancel_left_of_coprime hp.symm hm
  have h1 := Nat.mod_add_div r k
  have h2 := Nat.mod_add_div r' k
  change r % k=r' % k at modsame
  rw [modsame,hqi] at h1
  omega
private theorem narrow_strip (x A : ℕ) (hx : 0<x) (hcy : run A x=x) (y u : ℝ) (hu : 0≤u) :
    ((((oddDays A x).filter (fun i => y≤lheight (run i x) ∧ lheight (run i x)≤y+u)).card):ℝ) ≤
       (rank A x:ℝ)*(u+((A:ℝ)-alpha*rank A x))+(A.gcd (rank A x):ℝ) := by
  classical
  let K := rank A x
  let D : ℝ := (A:ℝ)-alpha*K
  let g := A.gcd K
  let S := (oddDays A x).filter (fun i => y≤lheight (run i x) ∧ lheight (run i x)≤y+u)
  change (S.card:ℝ)≤(K:ℝ)*(u+D)+(g:ℝ)
  by_cases hzero : K=0
  · have hc : S.card≤K := Finset.card_le_card (Finset.filter_subset _ _)
    rw [hzero] at hc
    have hsc : S.card=0 := by omega
    rw [hsc,hzero]
    simp
  have hK : 0<K := by omega
  have hKr : 0<(K:ℝ) := by exact_mod_cast hK
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ hK
  have hgr : 1≤(g:ℝ) := by exact_mod_cast hg
  let p := A/g
  let k := K/g
  have hpg : p*g=A := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hkg : k*g=K := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hk : 0<k := by
    by_contra hn
    have hz : k=0 := Nat.eq_zero_of_not_pos hn
    rw [hz,zero_mul] at hkg
    omega
  have hp : p.Coprime k := Nat.coprime_div_gcd_div_gcd hg
  have hdata (i) (hi : i∈S) : i<A ∧ run i x % 2=1 ∧ y≤lheight (run i x) ∧ lheight (run i x)≤y+u := by
    have hh := Finset.mem_filter.mp hi
    have hhh := Finset.mem_filter.mp hh.1
    exact ⟨Finset.mem_range.mp hhh.1,hhh.2,hh.2⟩
  have hrank (i) (hi : i∈S) : rank i x<K := rank_strict (hdata i hi).2.1 (hdata i hi).1
  have hrkg (i) (hi : i∈S) : rank i x<g*k := by rw [Nat.mul_comm g k,hkg]; exact hrank i hi
  let F := fun i => label p k g i (rank i x)
  have inj : Set.InjOn F (S:Set ℕ) := by
    intro i hi j hj he
    have rEq := label_inj hk hg hp (hrkg i hi) (hrkg j hj) he
    rcases lt_trichotomy i j with h|h|h
    · have hlt := rank_strict (hdata i hi).2.1 h
      omega
    · exact h
    · have hlt := rank_strict (hdata j hj).2.1 h
      omega
  have hm := err_mono hx
  have hEA : err A x=D := by simp [err,hcy,D,K]; ring
  have hD : 0≤D := by
    have hh := hm (show 0≤A by omega)
    change err 0 x≤err A x at hh
    simpa [err_zero,hEA] using hh
  have herr0 (i : ℕ) : 0≤err i x := by
    have hh := hm (show 0 ≤ i from Nat.zero_le _)
    change err 0 x≤err i x at hh
    simpa [err_zero] using hh
  have herrD (i) (hi : i∈S) : err i x≤D := by
    have hh := hm (Nat.le_of_lt (hdata i hi).1)
    change err i x≤err A x at hh
    rwa [hEA] at hh
  have hF (i : ℕ) : (F i : ℝ)=(A:ℝ)*(rank i x)-(K:ℝ)*i+(rank i x/k:ℕ) := by
    have hpr : (p:ℝ)*g=A := by exact_mod_cast hpg
    have hkr : (k:ℝ)*g=K := by exact_mod_cast hkg
    unfold F label tag
    push_cast only [Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast]
    rw [←hpr,←hkr]
    ring
  let b := (K:ℝ)*(u+D)+(g:ℝ)-1
  have hb : 0≤b := by
    dsimp [b]
    have hh := mul_nonneg hKr.le (add_nonneg hu hD)
    linarith
  have width (i : ℕ) (hi : i∈S) (j : ℕ) (hj : j∈S) : (F i:ℝ)-(F j:ℝ)≤b := by
    have hheight : lheight (run i x)-lheight (run j x)≤u := by
      have := (hdata i hi).2.2.2
      have := (hdata j hj).2.2.1
      linarith
    have hq : rank i x/k<g := (Nat.div_lt_iff_lt_mul hk).mpr (hrkg i hi)
    have hqr : ((rank i x/k:ℕ):ℝ)+1≤(g:ℝ) := by exact_mod_cast hq
    have hq0 : 0≤((rank j x/k:ℕ):ℝ) := by positivity
    have rank0 : 0≤(rank j x:ℝ) := by positivity
    have ranki : (rank i x:ℝ)≤K := by exact_mod_cast (hrank i hi).le
    have hphase : (A:ℝ)*rank i x-K*i-((A:ℝ)*rank j x-K*j) =
        (K:ℝ)*(lheight (run i x)-lheight (run j x)) -
        K*(err i x-err j x) + ((rank i x:ℝ)-rank j x)*D := by
      dsimp [err,D]
      ring
    have hc : -((K:ℝ)*(err i x-err j x)) + ((rank i x:ℝ)-rank j x)*D ≤ (K:ℝ)*D := by
      rcases le_total i j with ord|ord
      · have hle : (rank i x:ℝ)≤rank j x := by exact_mod_cast rank_mono x ord
        have hbe := mul_le_mul_of_nonneg_left (show err j x-err i x≤D by linarith [herr0 i,herrD j hj]) hKr.le
        have hsign := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hD
        linarith
      · have hle : err j x≤err i x := hm ord
        have hsign := mul_nonneg hKr.le (sub_nonneg.mpr hle)
        have hbe := mul_le_mul_of_nonneg_right (show (rank i x:ℝ)-rank j x≤K by linarith) hD
        linarith
    rw [hF,hF]
    dsimp [b]
    have hh := mul_le_mul_of_nonneg_left hheight hKr.le
    linarith
  have total := card_integer_image F inj b hb width
  dsimp [b] at total
  linarith

theorem ridgeGridFrozen :
    by
      classical
      exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let h : ℕ → ℕ → ℝ := fun i x => Real.log (X i x : ℝ) / Real.log 2; ∀ x A : ℕ, C x A → ∀ y u : ℝ, 0 ≤ u → (((O A x).filter (fun i => y ≤ h i x ∧ h i x ≤ y + u)).card : ℝ) ≤ (W A x : ℝ) * (u + D A x) + (Nat.gcd A (W A x) : ℝ)) := by
  classical
  change ∀ x A : ℕ, (0<x ∧ 0<A ∧ run A x=x ∧ ∀ j : ℕ,0<j → j<A → run j x≠x) →
    ∀ y u : ℝ, 0≤u →
      ((((oddDays A x).filter (fun i => y≤lheight (run i x) ∧ lheight (run i x)≤y+u)).card):ℝ) ≤
        (rank A x:ℝ)*(u+((A:ℝ)-alpha*rank A x))+(A.gcd (rank A x):ℝ)
  intro x A hc y u hu
  exact narrow_strip x A hc.1 hc.2.2.1 y u hu

end EsythiumRidgeGrid

theorem Conjectures.Collatz.RidgeGrid : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun t x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) t; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => X i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let C : ℕ → ℕ → Prop := fun x A => 0 < x ∧ 0 < A ∧ X A x = x ∧ ∀ j : ℕ, 0 < j → j < A → X j x ≠ x; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun A x => (A : ℝ) - a * (W A x : ℝ); let h : ℕ → ℕ → ℝ := fun i x => Real.log (X i x : ℝ) / Real.log 2; ∀ x A : ℕ, C x A → ∀ y u : ℝ, 0 ≤ u → (((O A x).filter (fun i => y ≤ h i x ∧ h i x ≤ y + u)).card : ℝ) ≤ (W A x : ℝ) * (u + D A x) + (Nat.gcd A (W A x) : ℝ))) := by
  exact EsythiumRidgeGrid.ridgeGridFrozen
