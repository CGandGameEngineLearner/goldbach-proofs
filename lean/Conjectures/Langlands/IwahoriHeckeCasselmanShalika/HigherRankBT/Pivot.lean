
import Mathlib.Tactic.Ring
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Operations


namespace LanglandsGroups.HigherRankBT
noncomputable section
open Matrix
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  {π : R} {n : ℕ}
open Weyl
variable [IsFractionRing R F]

/-- A pivot already isolated in its row and column. -/
def Isolated (g : GL (Fin n) F) (i : Fin n) : Prop :=
  ∃ j, g.val i j ≠ 0 ∧ (∀ l, l ≠ j → g.val i l = 0) ∧ (∀ k, k ≠ i → g.val k j = 0)

theorem row_nonzero (g : GL (Fin n) F) (i : Fin n) : ∃ j, g.val i j ≠ 0 := by
  by_contra! h
  have hh := congrArg (fun A : Matrix (Fin n) (Fin n) F => A i i) g.val_inv
  simp [Matrix.mul_apply, h] at hh



private theorem level_ratio (hp : Irreducible π) {x y : F} {z a : ℤ}
    (u : Rˣ) (h : y = (algebraMap R F) π ^ z * (algebraMap R F) u.val) (hx : Level π (a+z) x) :
    Level π a (-(x / y)) := by
  obtain ⟨r,rfl⟩ := hx
  apply Level.neg
  refine ⟨r * ↑u⁻¹, ?_⟩
  rw [h, zpow_add₀ (pi_ne F hp), map_mul, div_eq_iff (mul_ne_zero
    (zpow_ne_zero _ (pi_ne F hp)) (u.isUnit.map (algebraMap R F)).ne_zero)]
  symm
  calc
    _ = ((algebraMap R F) π ^ a * (algebraMap R F) π ^ z * (algebraMap R F) r) * ((algebraMap R F) (↑u⁻¹) * (algebraMap R F) u.val) := by ring
    _ = _ := by rw [← map_mul, Units.inv_mul, map_one, mul_one]

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- First minimize valuation, then maximize row index, then minimize column index. -/
theorem choose_pivot (hp : Irreducible π) (g : GL (Fin n) F) (s : Finset (Fin n))
    (hs : s.Nonempty) (fixed : ∀ i ∉ s, Isolated g i) :
    ∃ i ∈ s, ∃ j, g.val i j ≠ 0 ∧
      (∀ k, Level π (d k i) (-(g.val k j / g.val i j))) ∧
      (∀ l, Level π (d j l) (-(g.val i l / g.val i j))) := by
  classical
  have fac (i j : Fin n) : ∃ z : ℤ, ∃ u : Rˣ, g.val i j ≠ 0 →
      g.val i j = (algebraMap R F) π ^ z * (algebraMap R F) u.val := by
    by_cases h : g.val i j = 0
    · exact ⟨0,1,fun hh => (hh h).elim⟩
    obtain ⟨z,u,hu⟩ := factor_entry hp h
    exact ⟨z,u,fun _ => hu⟩
  choose z u hu using fac
  let T := Finset.univ.filter fun p : Fin n × Fin n => p.1 ∈ s ∧ g.val p.1 p.2 ≠ 0
  have hT : T.Nonempty := by
    obtain ⟨i,hi⟩ := hs
    obtain ⟨j,hj⟩ := row_nonzero g i
    exact ⟨(i,j),by simp [T,hi,hj]⟩
  let key := fun p : Fin n × Fin n => toLex (z p.1 p.2, toLex (-(p.1.val : ℤ), p.2.val))
  obtain ⟨⟨i,j⟩,hij,H⟩ := T.exists_min_image key hT
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hij
  have bound (k l : Fin n) (hk : k ∈ s) (h : g.val k l ≠ 0) :
      z i j < z k l ∨ z i j = z k l ∧ (-(i.val : ℤ) < -(k.val : ℤ) ∨
        -(i.val : ℤ) = -(k.val : ℤ) ∧ j.val ≤ l.val) := by
    have := H (k,l) (by simp [T,hk,h])
    simpa only [key, Prod.Lex.le_iff, ofLex_toLex] using this
  refine ⟨i,hij.1,j,hij.2,fun k => ?_,fun l => ?_⟩
  · apply level_ratio hp _ (hu i j hij.2)
    by_cases h : g.val k j = 0
    · rw [h]; exact Level.zero _ _
    have hk : k ∈ s := by
      by_contra hk
      obtain ⟨l,_,hr,hc⟩ := fixed k hk
      have e : j = l := Classical.byContradiction fun hn => h (hr j hn)
      subst l
      exact hij.2 (hc i (by rintro rfl; exact hk hij.1))
    rw [hu k j h, level_unit hp]
    have := bound k j hk h
    unfold d
    split <;> omega
  · apply level_ratio hp _ (hu i j hij.2)
    by_cases h : g.val i l = 0
    · rw [h]; exact Level.zero _ _
    rw [hu i l h, level_unit hp]
    have := bound i l hij.1 h
    unfold d
    split <;> omega

/-- Simultaneous row and column elimination keeps every old isolated pivot. -/
theorem isolate_all (hp : Irreducible π) (g : GL (Fin n) F) (s : Finset (Fin n))
    (fixed : ∀ i ∉ s, Isolated g i) :
    ∃ a ∈ iw π F n hp, ∃ b ∈ iw π F n hp, ∀ k, Isolated (a*g*b) k := by
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hs
    · exact ⟨1, (iw π F n hp).one_mem, 1, (iw π F n hp).one_mem,
        by simpa [he] using fun i => fixed i (by simp [he])⟩
    obtain ⟨i,hi,j,hpiv,hr,hc⟩ := choose_pivot hp g s hs fixed
    obtain ⟨a,ha,ra⟩ := clear_rows hp i _ hr g .univ
    obtain ⟨b,hb,cb⟩ := clear_cols hp j _ hc (a*g) .univ
    simp only [Finset.mem_univ, true_and] at ra cb
    have row (l : Fin n) : (a*g).val i l = g.val i l := by simp [ra]
    have col (k : Fin n) (hk : k ≠ i) : (a*g).val k j = 0 := by
      simp [ra,hk,div_mul_cancel₀ _ hpiv]
    have old (k l : Fin n) (hk : k ≠ i) : (a*g*b).val k l =
        g.val k l + -(g.val k j / g.val i j) * g.val i l := by
      rw [cb, col k hk, ra]
      simp [hk]
    have nextFixed : ∀ k ∉ s.erase i, Isolated (a*g*b) k := by
      intro k hk
      by_cases e : k = i
      · subst k
        refine ⟨j, by simpa [cb,row] using hpiv, fun l hl => ?_,fun l hl => ?_⟩
        · simp [cb,row,hl,div_mul_cancel₀ _ hpiv]
        · simp [cb,col l hl]
      obtain ⟨l,hn,hrow,hcol⟩ := fixed k (by simpa [e] using hk)
      have hzero := hcol i (Ne.symm e)
      have hkj := hrow j (by rintro rfl; exact hpiv hzero)
      refine ⟨l, by simpa [old k l e,hkj] using hn, fun r hrl => ?_, fun r hrk => ?_⟩
      · simp [old k r e,hkj,hrow r hrl]
      · by_cases hri : r = i
        · subst r; simp [cb,row,hzero]
        · simp [old r l hri,hzero,hcol r hrk]
    obtain ⟨c,hc',e,he,H⟩ := ih _ (Finset.erase_ssubset hi) _ nextFixed
    exact ⟨c*a,(iw π F n hp).mul_mem hc' ha,b*e,(iw π F n hp).mul_mem hb he,
      by simpa only [mul_assoc] using H⟩

end
end LanglandsGroups.HigherRankBT
