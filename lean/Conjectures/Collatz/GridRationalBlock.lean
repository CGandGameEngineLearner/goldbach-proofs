import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace EsythiumGridRational
private def BV (g : ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ m : ℕ, ∀ x : ℕ → ℝ, (∀ i : ℕ, i<m → x i≤x (i+1)) → x m≤x 0+1 →
    (∑ i ∈ Finset.range m,|g (x (i+1))-g (x i)|) ≤ d
private def reg (H : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, H (x+1)=H x) ∧ ∀ x y : ℝ, |H x-H y|≤|x-y|
private def diff (a : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ := H (x+a)-H x
private noncomputable def gridSum (g : ℝ → ℝ) (q : ℕ) (b x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range q,g (x+(i:ℝ)*b)
private theorem even_sum_le (f : ℕ → ℝ) (h : ∀ i,0≤f i) (q : ℕ) :
    (∑ i ∈ Finset.range q, f (2*i)) ≤ ∑ i ∈ Finset.range (2*q), f i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ]
    change _ ≤ ∑ i ∈ Finset.range ((2*q+1)+1), f i
    rw [Finset.sum_range_succ,Finset.sum_range_succ f,Finset.sum_range_succ f]
    linarith [h (2*q+1)]

private theorem cell_estimate {g : ℝ→ℝ} {d : ℝ} (hv : BV g d) (q : ℕ) (x b : ℝ)
    (span : (q:ℝ)*b=1) (z : ℕ→ℝ)
    (bounds : ∀ i, i<q → x+(i:ℝ)*b≤z i ∧ z i≤x+(i+1:ℕ)*b) :
    |(∑ i ∈ Finset.range q, g (z i)) - gridSum g q b x| ≤ d := by
  let v : ℕ→ℝ := fun i => if i % 2=0 then x+((i/2:ℕ):ℝ)*b else z (i/2)
  have even (i : ℕ) : v (2*i)=x+(i:ℝ)*b := by simp [v]
  have odd (i : ℕ) : v (2*i+1)=z i := by simp [v,Nat.add_div]
  have mono : ∀ i, i<2*q → v i≤v (i+1) := by
    intro i hi
    let j := i/2
    have hj : j<q := by dsimp [j]; omega
    by_cases he : i % 2=0
    · have hindex : i=2*j := by dsimp [j]; omega
      rw [hindex,even,odd]
      exact (bounds j hj).1
    · have hindex : i=2*j+1 := by dsimp [j]; omega
      rw [hindex,odd,show 2*j+1+1=2*(j+1) by omega,even]
      exact (bounds j hj).2
  have hbound := hv (2*q) v mono (by
    have hzero : v 0=x := by simp [v]
    rw [even,hzero,span])
  let f : ℕ→ℝ := fun i => |g (v (i+1))-g (v i)|
  have hsum := even_sum_le f (fun i => abs_nonneg _) q
  have heq : (∑ i ∈ Finset.range q,|g (z i)-g (x+(i:ℝ)*b)|) =
    ∑ i ∈ Finset.range q, f (2*i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [f,even,odd]
  unfold gridSum
  rw [←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans (heq.le.trans (hsum.trans hbound))

private theorem grid_period {g : ℝ→ℝ} (hper : Function.Periodic g 1)
    (q : ℕ) (b : ℝ) (span : (q:ℝ)*b=1) : Function.Periodic (gridSum g q b) b := by
  intro x
  let f := fun i : ℕ => g (x+(i:ℝ)*b)
  have heq : (∑ i ∈ Finset.range q,f (i+1))+f 0 =
       (∑ i ∈ Finset.range q,f i)+f q :=
    (Finset.sum_range_succ' f q).symm.trans (Finset.sum_range_succ f q)
  have he : f q=f 0 := by simp [f,span,hper x]
  rw [he] at heq
  unfold gridSum
  calc _ = ∑ i ∈ Finset.range q,f (i+1) := by
         apply Finset.sum_congr rfl
         intro i hi
         dsimp [f]
         congr 1
         push_cast
         ring
       _ = _ := add_right_cancel heq

private theorem grid_osc {g : ℝ→ℝ} (hper : Function.Periodic g 1) {d : ℝ} (hv : BV g d)
    (q : ℕ) (b : ℝ) (hb : 0<b) (span : (q:ℝ)*b=1) (x y : ℝ) :
    |gridSum g q b y-gridSum g q b x|≤d := by
  let n : ℤ := ⌊(y-x)/b⌋
  let y' := y-(n:ℝ)*b
  have h1 : (n:ℝ)*b≤y-x := (le_div_iff₀ hb).mp (Int.floor_le _)
  have h2 : y-x<((n:ℝ)+1)*b := (div_lt_iff₀ hb).mp (Int.lt_floor_add_one _)
  have he := (grid_period hper q b span).sub_zsmul_eq (x:=y) n
  have hy : gridSum g q b y'=gridSum g q b y := by simpa [y',zsmul_eq_mul] using he
  rw [←hy]
  exact cell_estimate hv q x b span (fun i => y'+(i:ℝ)*b) (by
    intro i hi
    dsimp [y']
    push_cast
    constructor <;> linarith)

private theorem periodic_reduce {f : ℝ→ℝ} (h : Function.Periodic f 1) (x : ℝ) :
    f (x-(⌊x⌋:ℝ))=f x := by simpa [zsmul_eq_mul] using h.sub_zsmul_eq (x:=x) ⌊x⌋
private theorem reduce_mem (x : ℝ) : x-(⌊x⌋:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
  constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]

private theorem grid_coboundary_bound (H : ℝ→ℝ) (hreg : reg H) (a d : ℝ)
    (hv : BV (diff a H) d) (q : ℕ) (b : ℝ) (hb : 0<b) (span : (q:ℝ)*b=1) (x : ℝ) :
    |gridSum (diff a H) q b x|≤d := by
  let J := gridSum H q b
  have hH : Function.Periodic H 1 := hreg.1
  have hD : Function.Periodic (diff a H) 1 := by
    intro z
    simp only [diff,show z+1+a=z+a+1 by ring,hH (z+a),hH z]
  have hJ : Function.Periodic J 1 := by
    intro z
    apply Finset.sum_congr rfl
    intro i hi
    rw [show z+1+(i:ℝ)*b=z+(i:ℝ)*b+1 by ring,hH]
  have contH : Continuous H := by
    apply Metric.continuous_iff.mpr
    intro z ε hε
    refine ⟨ε,hε,?_⟩
    intro w hw
    simpa only [Real.dist_eq] using (hreg.2 w z).trans_lt hw
  have hcont : Continuous J := by
    unfold J gridSum
    fun_prop
  have identity (z : ℝ) : gridSum (diff a H) q b z=J (z+a)-J z := by
    unfold J gridSum
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [diff,show z+(i:ℝ)*b+a=z+a+(i:ℝ)*b by ring]
  obtain ⟨v,hv',hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)) hcont.continuousOn
  obtain ⟨w,hw',hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)) hcont.continuousOn
  have hmaxD : gridSum (diff a H) q b v≤0 := by
    rw [identity]
    have hh : J ((v+a)-(⌊v+a⌋:ℝ))≤J v := hmax (reduce_mem (v+a))
    rw [periodic_reduce hJ] at hh
    linarith
  have hminD : 0≤gridSum (diff a H) q b w := by
    rw [identity]
    have hh : J w≤J ((w+a)-(⌊w+a⌋:ℝ)) := hmin (reduce_mem (w+a))
    rw [periodic_reduce hJ] at hh
    linarith
  have h1 := (abs_sub_le_iff.mp (grid_osc hD hv q b hb span v x)).1
  have h2 := (abs_sub_le_iff.mp (grid_osc hD hv q b hb span x w)).1
  exact abs_le.mpr ⟨by linarith,by linarith⟩
private theorem mesh_perm (q : ℕ) (hq : 0<q) (p : ℤ) (hp : p.natAbs.Coprime q) :
    ∃ σ : Fin q ≃ Fin q, ∀ i : Fin q, ∃ m : ℤ,
      (i:ℝ)*(p:ℝ)=((σ i:ℕ):ℝ)+(q:ℝ)*(m:ℝ) := by
  let b := (p % (q:ℤ)).toNat
  have hqz : (q:ℤ)≠0 := by exact_mod_cast Nat.ne_of_gt hq
  have hbz : (b:ℤ)=p % (q:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hqz)
  have hcop : b.Coprime q := by
    change b.gcd q=1
    rw [←Int.gcd_natCast_natCast b q,hbz,Int.gcd_emod,Int.gcd_eq_natAbs]
    simpa using hp
  let F : Fin q→Fin q := fun i => ⟨(i.val*b) % q,Nat.mod_lt _ hq⟩
  have hinj : Function.Injective F := by
    intro i j he
    have hc := congrArg Fin.val he
    have hr := Nat.ModEq.cancel_right_of_coprime hcop.symm (show i.val*b ≡ j.val*b [MOD q] from hc)
    apply Fin.ext
    simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using hr
  let σ := Equiv.ofBijective F ⟨hinj,Finite.surjective_of_injective hinj⟩
  refine ⟨σ,?_⟩
  intro i
  let c := i.val*b/q
  let m : ℤ := c+(i.val:ℤ)*(p/(q:ℤ))
  refine ⟨m,?_⟩
  have hh : (σ i).val+q*c=i.val*b := Nat.mod_add_div _ _
  have hh' : ((σ i).val:ℤ)+(q:ℤ)*c=(i.val:ℤ)*b := by exact_mod_cast hh
  have he : (b:ℤ)+(q:ℤ)*(p/(q:ℤ))=p := by rw [hbz]; exact Int.emod_add_mul_ediv _ _
  have hz : (i.val:ℤ)*p=(σ i).val+(q:ℤ)*m := by
    calc _ = (i.val:ℤ)*((b:ℤ)+(q:ℤ)*(p/(q:ℤ))) := congrArg (fun z : ℤ => (i.val:ℤ)*z) he.symm
         _ = _ := by dsimp [m]; nlinarith only [hh']
  exact_mod_cast hz

private theorem orbit_grid (g : ℝ→ℝ) (per : Function.Periodic g 1) (d : ℝ) (hv : BV g d)
    (q : ℕ) (hq : 0<q) (p : ℤ) (hp : p.natAbs.Coprime q) (a x : ℝ)
    (happ : |(q:ℝ)*a-p| * q≤1) :
    ∃ t : ℝ, |(∑ i ∈ Finset.range q,g (x+(i:ℝ)*a))-gridSum g q (1/q) t|≤d := by
  classical
  let b : ℝ := 1/q
  have hqr : 0<(q:ℝ) := by exact_mod_cast hq
  have hb : 0<b := by dsimp [b]; positivity
  have span : (q:ℝ)*b=1 := by dsimp [b]; field_simp
  let δ := (q:ℝ)*a-(p:ℝ)
  let t := if 0≤δ then x else x-b
  obtain ⟨σ,hσ⟩ := mesh_perm q hq p hp
  let idx (r : ℕ) : Fin q := σ.symm ⟨r % q,Nat.mod_lt _ hq⟩
  let z (r : ℕ) : ℝ := x+(r:ℝ)*b+((idx r).val:ℝ)*δ*b
  have reindex : (∑ i ∈ Finset.range q,g (x+(i:ℝ)*a)) = ∑ r ∈ Finset.range q,g (z r) := by
    calc _ = ∑ i : Fin q,g (x+(i.val:ℝ)*a) := (Fin.sum_univ_eq_sum_range _ _).symm
         _ = ∑ i : Fin q,g (z ((σ i).val)) := by
           apply Finset.sum_congr rfl
           intro i hi
           obtain ⟨m,hm⟩ := hσ i
           have hit : idx ((σ i).val)=i := by
             unfold idx
             have hsame : (⟨(σ i).val % q,Nat.mod_lt _ hq⟩:Fin q)=σ i := Fin.ext (Nat.mod_eq_of_lt (σ i).isLt)
             rw [hsame,Equiv.symm_apply_apply]
           have align : x+(i.val:ℝ)*a=z ((σ i).val)+(m:ℝ)*1 := by
             unfold z
             rw [hit]
             dsimp [δ,b]
             field_simp
             nlinarith only [hm]
           rw [align,per.int_mul m]
         _ = ∑ r : Fin q,g (z r.val) := σ.sum_comp (fun r => g (z r.val))
         _ = _ := Fin.sum_univ_eq_sum_range (fun r : ℕ => g (z r)) q
  refine ⟨t,?_⟩
  rw [reindex]
  apply cell_estimate hv q t b span z
  intro r hr
  have hi : ((idx r).val:ℝ)≤q := by exact_mod_cast (idx r).isLt.le
  have hi0 : 0≤((idx r).val:ℝ) := by positivity
  have habs : |((idx r).val:ℝ)*δ|≤1 := by
    rw [abs_mul,abs_of_nonneg hi0,mul_comm]
    exact (mul_le_mul_of_nonneg_left hi (abs_nonneg δ)).trans happ
  have hbnd := abs_le.mp habs
  by_cases hs : 0≤δ
  · have hleft := mul_nonneg (mul_nonneg hi0 hs) hb.le
    have hright := mul_le_mul_of_nonneg_right hbnd.2 hb.le
    simp only [t,ite_eq_left hs,z,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith
  · have hleft := mul_le_mul_of_nonneg_right hbnd.1 hb.le
    have hright := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hi0 (le_of_not_ge hs)) hb.le
    simp only [t,ite_eq_right hs,z,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith

private theorem telesc (H : ℝ→ℝ) (a x : ℝ) (q : ℕ) :
    (∑ i ∈ Finset.range q,diff a H (x+(i:ℝ)*a))=H (x+(q:ℝ)*a)-H x := by
  calc _ = ∑ i ∈ Finset.range q, (H (x+((i+1:ℕ):ℝ)*a)-H (x+(i:ℝ)*a)) := by
         apply Finset.sum_congr rfl
         intro i hi
         unfold diff
         push_cast
         rw [show x+(i:ℝ)*a+a=x+((i:ℝ)+1)*a by ring]
       _ = _ := by simpa using Finset.sum_range_sub (fun i : ℕ => H (x+(i:ℝ)*a)) q

theorem gridRationalBlockFrozen :
    by
      classical
      exact (let BV : (ℝ → ℝ) → ℝ → Prop := fun g d => ∀ m : ℕ, ∀ x : ℕ → ℝ, (∀ i : ℕ, i < m → x i ≤ x (i + 1)) → x m ≤ x 0 + 1 → (∑ i ∈ Finset.range m, |g (x (i + 1)) - g (x i)|) ≤ d; let Reg : (ℝ → ℝ) → Prop := fun H => (∀ x : ℝ, H (x + 1) = H x) ∧ ∀ x y : ℝ, |H x - H y| ≤ |x - y|; let D : ℝ → (ℝ → ℝ) → ℝ → ℝ := fun a H x => H (x + a) - H x; ∀ a : ℝ, ∀ H : ℝ → ℝ, Reg H → ∀ d : ℝ, 0 ≤ d → BV (D a H) d → ∀ q : ℕ, 0 < q → ∀ p : ℤ, Nat.Coprime p.natAbs q → |(q : ℝ) * a - p| * q ≤ 1 → ∀ x : ℝ, |H (x + q * a) - H x| ≤ 4 * d) := by
  classical
  change ∀ a : ℝ, ∀ H : ℝ→ℝ, reg H → ∀ d : ℝ, 0≤d → BV (diff a H) d →
    ∀ q : ℕ, 0<q → ∀ p : ℤ, p.natAbs.Coprime q →
      |(q:ℝ)*a-p| * q≤1 → ∀ x : ℝ, |H (x+(q:ℝ)*a)-H x|≤4*d
  intro a H hreg d hd hv q hq p hp hpa x
  have hH : Function.Periodic H 1 := hreg.1
  have hD : Function.Periodic (diff a H) 1 := by
    intro z
    simp only [diff,show z+1+a=z+a+1 by ring,hH (z+a),hH z]
  have hqr : 0<(q:ℝ) := by exact_mod_cast hq
  obtain ⟨t,hor⟩ := orbit_grid (diff a H) hD d hv q hq p hp a x hpa
  have hmesh := grid_coboundary_bound H hreg a d hv q (1/q) (by positivity) (by field_simp) t
  rw [telesc] at hor
  have ht := abs_le.mp hor
  have hm := abs_le.mp hmesh
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end EsythiumGridRational

theorem Conjectures.Collatz.GridRationalBlock : (by
  classical
  exact (let BV : (ℝ → ℝ) → ℝ → Prop := fun g d => ∀ m : ℕ, ∀ x : ℕ → ℝ, (∀ i : ℕ, i < m → x i ≤ x (i + 1)) → x m ≤ x 0 + 1 → (∑ i ∈ Finset.range m, |g (x (i + 1)) - g (x i)|) ≤ d; let Reg : (ℝ → ℝ) → Prop := fun H => (∀ x : ℝ, H (x + 1) = H x) ∧ ∀ x y : ℝ, |H x - H y| ≤ |x - y|; let D : ℝ → (ℝ → ℝ) → ℝ → ℝ := fun a H x => H (x + a) - H x; ∀ a : ℝ, ∀ H : ℝ → ℝ, Reg H → ∀ d : ℝ, 0 ≤ d → BV (D a H) d → ∀ q : ℕ, 0 < q → ∀ p : ℤ, Nat.Coprime p.natAbs q → |(q : ℝ) * a - p| * q ≤ 1 → ∀ x : ℝ, |H (x + q * a) - H x| ≤ 4 * d)) := by
  exact EsythiumGridRational.gridRationalBlockFrozen
