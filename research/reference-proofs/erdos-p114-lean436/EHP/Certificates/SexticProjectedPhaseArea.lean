module

public import EHP.Certificates.SexticProjectedPhaseRows
public import EHP.Certificates.PairedHeightTable

@[expose] public section
noncomputable section
open Complex Polynomial Set Finset
open EHP.Certificates.SexticBands EHP.Certificates.SexticCubic

namespace EHP.Certificates.SexticPhase

def phaseMass (g : Grid) (t : Table) (c h : ℕ) : ℕ :=
  PairedStripGrid.heightSum (fun i => t.lower i (projectionRange g i c h) (2*g.cap) t.bins) g.N

private theorem area_on_phase_rectangle {g : Grid} {t : Table} {a w c h : ℕ}
    (hN : 0<g.N) (hH : 0<g.H) (prod : g.H*g.scale=20000*65536)
    (heven : 2*(g.N/2)=g.N) (hend : a+w≤2*g.N) (bins : 0<t.bins)
    (extent : t.bins*t.stride=g.third*65536) (rows : Rows g t a w 0 g.N)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (φ β : ℝ) (top : p.coeff 4=(‖p.coeff 4‖:ℂ)*exp ((φ:ℂ)*I))
    (low : ∀ v : ℝ, |(p.coeff 3*exp ((v:ℂ)*I)).im|=‖p.coeff 3‖*|Real.sin (v+β)|)
    (hf : g.fourth.Contains (1000*‖p.coeff 4‖)) (hg : 1000*‖p.coeff 3‖=g.third)
    (ph : φ∈angleCell g.N a w) (lb : β∈angleCell g.N c h) :
    (Real.pi/g.N)*((1/(g.H:ℝ))*(phaseMass g t c h:ℝ)) ≤ lineDeficit p := by
  rw [phaseMass,PairedStripGrid.heightSum_eq]
  apply lineDeficit_ge_variable_height_bands p hp (by omega) hc g.N g.H g.cap hN
  intro i hi θ ang
  exact (rows i (Nat.zero_le i) hi).witness hN hH prod heven hend bins extent p hp hd hc
    φ β θ top low hf hg ⟨ang.1.le,ang.2.le⟩ ph lb

/-- Each interval in the quartic phase has its own table. The cubic phase
is fixed across all source directions in each angular sum. -/
inductive Covered (g : Grid) (target : ℕ) : ℕ → ℕ → Prop
  | leaf (a w : ℕ) (endphase : a+w≤2*g.N) (t : Table) (bins : 0<t.bins)
      (stride : t.bins*t.stride=g.third*65536) (rows : Rows g t a w 0 g.N)
      (nLow widthLow : ℕ) (nonempty : 0<nLow) (broad : g.N≤nLow*widthLow)
      (enough : ∀ j : Fin nLow, target≤phaseMass g t (j.val*widthLow) widthLow) :
      Covered g target a w
  | join (a l r : ℕ) (left : Covered g target a l) (right : Covered g target (a+l) r) :
      Covered g target a (l+r)

theorem Covered.locate {g : Grid} {target a w : ℕ} (tree : Covered g target a w)
    (hN : 0<g.N) (φ β : ℝ) (ph : φ∈angleCell g.N a w) (bRange : β∈Icc 0 Real.pi) :
    ∃ a w c h : ℕ, ∃ t : Table, φ∈angleCell g.N a w ∧ β∈angleCell g.N c h ∧
      a+w≤2*g.N ∧ 0<t.bins ∧ t.bins*t.stride=g.third*65536 ∧ Rows g t a w 0 g.N ∧
      target≤phaseMass g t c h := by
  induction tree with
  | leaf a w endphase t bins stride rows nLow width nonempty broad enough =>
    let step := Real.pi/(g.N:ℝ)
    have hpos : 0≤step := by dsimp [step]; positivity
    have full : (g.N:ℝ)*step=Real.pi := by dsimp [step]; field_simp [show (g.N:ℝ)≠0 by exact_mod_cast hN.ne']
    have reach : Real.pi ≤ (nLow:ℝ)*((width:ℝ)*step) := calc
      Real.pi = (g.N:ℝ)*step := full.symm
      _ ≤ ((nLow:ℝ)*width)*step :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast broad) hpos
      _ = _ := by ring
    obtain ⟨j,lower,upper⟩ := exists_uniform_cell nLow nonempty β ((width:ℝ)*step)
      bRange.1 (bRange.2.trans reach)
    refine ⟨a,w,j.val*width,width,t,ph,?_,endphase,bins,stride,rows,enough j⟩
    change ((j.val*width:ℕ):ℝ)*step ≤ β ∧ β ≤ ((j.val*width+width:ℕ):ℝ)*step
    constructor
    · convert lower using 1; push_cast; ring
    · convert upper using 1; push_cast; ring
  | join a l r _ _ left right =>
    rcases le_total φ (((a+l:ℕ):ℝ)*(Real.pi/g.N)) with lo|hi
    · exact left ⟨ph.1,lo⟩
    · exact right ⟨hi,by simpa only [Nat.add_assoc] using ph.2⟩

theorem affine_deficit_of_cover {g : Grid} {width target : ℕ}
    (hN : 0<g.N) (hH : 0<g.H) (prod : g.H*g.scale=20000*65536)
    (heven : 2*(g.N/2)=g.N) (broad : g.N≤6*width) (tree : Covered g target 0 width)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6) (hc : IsCentered p)
    (hf : g.fourth.Contains (1000*‖p.coeff 4‖)) (hg : 1000*‖p.coeff 3‖=g.third)
    (w u : ℂ) (hu : ‖u‖=1) : (Real.pi/g.N)*((1/(g.H:ℝ))*(target:ℝ)) ≤ affineLineDeficit p w u := by
  obtain ⟨r,hr,hdr,hcr,normr,_,_,line⟩ :=
    exists_centered_polynomial_for_target_line p hp (by omega) hc w u hu
  obtain ⟨q,hq,hdq,hcq,hdef,normq,φ,hφ,top⟩ :=
    exists_line_polynomial_with_reflected_phase r hr 6 (by decide) (hdr.trans hd) hcr
  obtain ⟨β,hβ,low⟩ := exists_absolute_sine_phase (q.coeff 3)
  have bound : Real.pi/(6:ℝ)≤(width:ℝ)*(Real.pi/g.N) := by
    have v : (g.N:ℝ)≤6*width := by exact_mod_cast broad
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by exact_mod_cast hN)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right v Real.pi_pos.le]
  have phase : φ∈angleCell g.N 0 width := by
    simpa only [angleCell,Nat.zero_add,Nat.cast_zero,zero_mul,Set.mem_Icc] using
      And.intro hφ.1 (hφ.2.trans bound)
  obtain ⟨a,b,c,h,t,ph,lb,stop,bins,stride,rows,enough⟩ := tree.locate hN φ β phase hβ
  have n₃ := (normq 3 (by decide)).trans (normr 3 (by decide))
  have n₄ := (normq 4 (by decide)).trans (normr 4 (by decide))
  have area := area_on_phase_rectangle hN hH prod heven stop bins stride rows q hq hdq hcq φ β
    top low (by rwa [n₄]) (by rwa [n₃]) ph lb
  rw [←line,←hdef]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by exact_mod_cast enough : (target:ℝ)≤phaseMass g t c h) (by positivity)) (by positivity)).trans area

end EHP.Certificates.SexticPhase
