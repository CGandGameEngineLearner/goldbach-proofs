import Conjectures.TriangleLogSaving.Ov03.Base
import Conjectures.TriangleLogSaving.Ov01.Realize

namespace OV03
open PairErasure Finset OV01

/- Adapted from the coefficient pairing and equations in OU02.Rank.
   Here all old readings are kept in the sum. -/
private theorem value_eq {C : Finset ℕ} (hs : C ⊆ D) (i : ℕ) :
    (OU02.value C i : ℝ) =
      ∑ x ∈ D, if x ∈ C then -Rank.coeff x i else Rank.coeff x i := by
  have e (x : ℕ) : (OU02.coef x i : ℝ) = Rank.coeff x i := by
    simp [OU02.coef, Rank.coeff]
  have ep (x : ℕ) : (if x ∈ C then -Rank.coeff x i else Rank.coeff x i) =
      Rank.coeff x i - 2 * (if x ∈ C then Rank.coeff x i else 0) := by
    split <;> ring
  have hd : D.filter (fun x => x ∈ C) = C := by
    ext x
    rw [mem_filter,and_iff_right_of_imp (fun h => hs h)]
  unfold OU02.value
  change (((∑ x ∈ D, OU02.coef x i) - 2 * ∑ x ∈ C, OU02.coef x i : ℤ) : ℝ) = _
  push_cast
  simp only [ep,sum_sub_distrib,← mul_sum,← sum_filter,hd,e]

set_option maxRecDepth 8192 in
theorem pairing {C : Finset ℕ} (hc : C ⊆ D) (d : ℕ → ℝ) :
    ∑ i ∈ I, (OU02.value C i : ℝ) * lin d i = 330254320 * obs C d := by
  simp only [value_eq hc,sum_mul]
  rw [sum_comm,obs,mul_sum]
  apply sum_congr rfl
  intro x hx
  have hx' : x ∈ I := mem_range.mpr (Nat.lt_trans (mem_range.mp hx) (by decide : 171 < 181))
  have hr := Rank.recover d hx'
  rw [ite_eq_left hx] at hr
  by_cases h : x ∈ C
  · simp only [ite_eq_left h,neg_mul,mul_neg,sum_neg_distrib,hr]
  · simp only [ite_eq_right h,hr]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem repaired_dir {C : Finset ℕ} (hc : C ∈ OU02.fixes) {i j k : ℕ}
    (hi : i ∈ fam) (hj : j ∈ fam) (hk : k ∈ fam) (hij : i < j) (hjk : j < k) :
    ∃ d : ℕ → ℝ, obs C d = 0 ∧ ∀ u ∈ I, lin d u ≠ 0 ↔ u = i ∨ u = j ∨ u = k := by
  let f := fun u => (OU02.value C u : ℝ)
  let g := fun u => (z 171 u : ℝ)
  let det := fun u v => f u * g v - f v * g u
  have out := fix_out hc
  have dbl := fix_double hc
  rw [← OU02.original] at out dbl
  have sep := (OU02.double_iff (fix_sub hc) out).mp dbl
  have nz (u : ℕ) (hu : u ∈ fam) (v : ℕ) (hv : v ∈ fam) (hn : u ≠ v) : det u v ≠ 0 := by
    apply sub_ne_zero.mpr
    dsimp only [f,g]
    exact_mod_cast sep u hu v hv hn
  let y := fun u => (if u = i then det j k else 0) + (if u = j then det k i else 0) +
    (if u = k then det i j else 0)
  have restrict3 (w : ℕ → ℝ) :
      ∑ u ∈ I, w u * y u = w i * det j k + w j * det k i + w k * det i j := by
    simp only [y,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',fam_sub hi,
      fam_sub hj,fam_sub hk,ite_true]
  have hy : ∀ a ∈ checks, ∑ u ∈ I, (z a u : ℝ) * y u = 0 := by
    intro a ha
    rw [restrict3 (fun u => (z a u : ℝ))]
    by_cases h : a = 171
    · subst a
      dsimp only [det,g]
      ring
    have ha' : a ∈ extra := by
      rw [checks,mem_Ico] at ha
      rw [extra,mem_Ico]
      omega
    rw [zeros _ ha' _ hi,zeros _ ha' _ hj,zeros _ ha' _ hk]
    simp
  obtain ⟨d,hd⟩ := realize y hy
  refine ⟨d,?_,?_⟩
  · have h0 : ∑ u ∈ I, f u * lin d u = 0 := by
      rw [sum_congr rfl (fun u hu => congrArg (f u * ·) (hd u hu)),restrict3]
      dsimp only [det]
      ring
    change ∑ u ∈ I, (OU02.value C u : ℝ) * lin d u = 0 at h0
    rw [pairing (fix_sub hc)] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  intro u hu
  rw [hd u hu]
  have hik := hij.trans hjk
  by_cases ui : u = i
  · simp [y,ui,hij.ne,hik.ne,nz _ hj _ hk hjk.ne]
  by_cases uj : u = j
  · simp [y,uj,hij.ne',hjk.ne,nz _ hk _ hi hik.ne']
  by_cases uk : u = k
  · simp [y,uk,hjk.ne',hik.ne',nz _ hi _ hj hij.ne]
  simp [y,ui,uj,uk]

end OV03
