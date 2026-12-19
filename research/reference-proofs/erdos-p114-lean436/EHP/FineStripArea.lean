module

public import EHP.FineStripComparison

@[expose] public section
noncomputable section
open Polynomial Complex Set Finset
open EHP.Certificates EHP.Certificates.FineStrip

namespace EHP.Certificates.FineStrip

def Phase.topHalf (b : Phase) (upper : Bool) : Phase :=
  let h := b.topWidth/2
  if upper then { b with topStart := b.topStart+h, topWidth := b.topWidth-h }
  else { b with topWidth := h }

def Phase.lowHalf (b : Phase) (upper : Bool) : Phase :=
  let h := b.lowWidth/2
  if upper then { b with lowStart := b.lowStart+h, lowWidth := b.lowWidth-h }
  else { b with lowWidth := h }

/-- At a terminal box the single angular sum must work for every phase
in that box. A point on a subdivision face lies in at least one child. -/
inductive Covered (g : Grid) (n d : ℕ) (height : Bin → ℕ×ℕ) (units : ℕ) : Phase → Prop
  | terminal (b : Phase) (ok : units≤g.mass n d height b) : Covered g n d height units b
  | top (b : Phase) (left : Covered g n d height units (b.topHalf false))
      (right : Covered g n d height units (b.topHalf true)) : Covered g n d height units b
  | low (b : Phase) (left : Covered g n d height units (b.lowHalf false))
      (right : Covered g n d height units (b.lowHalf true)) : Covered g n d height units b

theorem Covered.find {g : Grid} {n d : ℕ} {height : Bin→ℕ×ℕ} {units : ℕ}
    {b : Phase} (tree : Covered g n d height units b) (step φ γ : ℝ)
    (point : b.Contains step φ γ) :
    ∃ c : Phase, c.Contains step φ γ ∧ units≤g.mass n d height c := by
  induction tree with
  | terminal b ok => exact ⟨b,point,ok⟩
  | top b _ _ ih₁ ih₂ =>
    have he : b.topStart+b.topWidth/2+(b.topWidth-b.topWidth/2)=b.topStart+b.topWidth := by omega
    rcases le_total φ ((b.topStart+b.topWidth/2:ℕ)*step) with h|h
    · exact ih₁ ⟨⟨point.1.1,h⟩,point.2⟩
    · apply ih₂
      simpa only [Phase.Contains,Phase.topHalf,ite_true,he,Set.mem_Icc] using And.intro (And.intro h point.1.2) point.2
  | low b _ _ ih₁ ih₂ =>
    have he : b.lowStart+b.lowWidth/2+(b.lowWidth-b.lowWidth/2)=b.lowStart+b.lowWidth := by omega
    rcases le_total γ ((b.lowStart+b.lowWidth/2:ℕ)*step) with h|h
    · exact ih₁ ⟨point.1,⟨point.2.1,h⟩⟩
    · apply ih₂
      simpa only [Phase.Contains,Phase.lowHalf,ite_true,he,Set.mem_Icc] using And.intro point.1 (And.intro h point.2.2)

end EHP.Certificates.FineStrip

namespace EHP

theorem affine_deficit_of_fine_strip_cover
    (g : Grid) (gN : 0<g.count) (gx : 0<g.xDen) (gy : 0<g.yDen) (ga : 0<g.prodDen)
    (m d : ℕ) (hm : 3≤m) (hd₀ : 0<d) (caps : ℕ→ℚ) (v top : ℚ) (htop : 0≤top)
    (height : Bin→ℕ×ℕ) (checked : ∀s,g.valid m d caps v top s (height s))
    (units width : ℕ) (hw : 2*g.count≤(m+d)*width)
    (tree : Covered g (m+d) d height units ⟨0,width,0,g.count⟩)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=m+d) (hc : IsCentered p)
    (hcap : ∀j,d<j → j≤m+d → ‖p.coeff j‖≤(caps j:ℝ)) (hlin : (v:ℝ)≤‖p.coeff d‖)
    (hsmall : (top:ℝ)≤‖p.coeff (m+d-2)‖) (w u : ℂ) (hu : ‖u‖=1) :
    (Real.pi/g.count)*((units:ℝ)/g.heightDen) ≤ affineLineDeficit p w u := by
  let n := m+d
  let step := Real.pi/(g.count:ℝ)
  have hn : 0<n := by dsimp only [n]; omega
  have hNr : 0<(g.count:ℝ) := by exact_mod_cast gN
  obtain ⟨r,hr,hdr,hcr,normr,_,_,hline⟩ :=
    exists_centered_polynomial_for_target_line p hp (by omega) hc w u hu
  obtain ⟨q,hq,hdq,hcq,hdef,normq,φ,hφ,phase⟩ :=
    exists_line_polynomial_with_short_phase r hr n (by dsimp only [n]; omega) (hdr.trans hd) hcr
  have normeq (j : ℕ) (hj : 0<j) (hjn : j≤n) : ‖q.coeff j‖=‖p.coeff j‖ := (normq j hjn).trans (normr j hj)
  obtain ⟨γ,hγ,gamma⟩ := exists_absolute_sine_phase (q.coeff d)
  have wreal : 2*(g.count:ℝ)≤(n:ℝ)*width := by exact_mod_cast hw
  have endTop : 2*Real.pi/(n:ℝ)≤(width:ℝ)*step := by
    dsimp only [step]
    field_simp [hNr.ne',show (n:ℝ)≠0 by exact_mod_cast hn.ne']
    linarith only [wreal]
  have endLow : (g.count:ℝ)*step=Real.pi := by dsimp [step]; field_simp
  have root : (⟨0,width,0,g.count⟩:Phase).Contains step φ γ := by
    simpa only [Phase.Contains,Nat.zero_add,Nat.cast_zero,zero_mul,endLow,Set.mem_Icc] using
      And.intro (And.intro hφ.1 (hφ.2.trans endTop)) hγ
  obtain ⟨b,hb,area⟩ := tree.find step φ γ root
  let W (i : ℕ) := height (g.bin n d b i)
  let A (i : ℕ) := ((W i).1:ℝ)/g.heightDen
  let C (i : ℕ) := ((W i).2:ℝ)/g.heightDen
  have ok (i : ℕ) := checked (g.bin n d b i)
  have pos (i : ℕ) (_ : i<g.count) : 0≤A i ∧ A i≤C i := by
    have h : (W i).1≤(W i).2 := (ok i).1
    exact ⟨by dsimp [A]; positivity,div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)⟩
  let bad (θ h : ℝ) := ¬(realHasseSlice q d (exp ((θ:ℂ)*I)) h).Splits
  have comp := paired_grid_height_sum_le_lineDeficit q hq (by dsimp only [n] at hdq; omega) hcq g.count gN A C pos bad
    (fun _ _ hh => ⟨d,by dsimp only [n] at hdq; omega,hh⟩) (by
      intro i hi θ hθ
      have useTest (t : ℕ) (pa : Bool) (ht : g.test m d caps v top (g.bin n d b i) t pa)
          (h : ℝ) (hh : |h|≤(t:ℝ)/g.heightDen) :=
        g.slice_of_test gN gx gy ga q hq m d hm hdq hcq caps v top htop
          (fun j hj hjn => (normeq j (by omega) hjn).le.trans (hcap j hj hjn))
          (hlin.trans_eq (normeq d hd₀ (by dsimp [n]; omega)).symm)
          (hsmall.trans_eq (normeq (n-2) (by dsimp [n]; omega) (Nat.sub_le ..)).symm)
          φ γ θ phase gamma b hb i hθ t pa ht h hh
      constructor
      · intro h hh
        have ht : 0<(W i).1 := by
          by_contra! hz
          have he : A i=0 := by simp [A,Nat.eq_zero_of_le_zero hz]
          exact (not_lt_of_ge hh.2) (he ▸ hh.1)
        have y : |h|≤A i := by rw [abs_of_pos hh.1]; exact hh.2
        exact ⟨useTest _ false ((ok i).2.1 ht) h y,
          useTest _ false ((ok i).2.1 ht) (-h) (by simpa only [abs_neg] using y)⟩
      · intro h hh
        have hpos : 0<h := (pos i hi).1.trans_lt hh.1
        have ht : 0<(W i).2 := by
          by_contra! hz
          have he : C i=0 := by simp [C,Nat.eq_zero_of_le_zero hz]
          exact (not_lt_of_ge hh.2) (he ▸ hpos)
        have y : |h|≤C i := by rw [abs_of_pos hpos]; exact hh.2
        exact useTest _ true ((ok i).2.2 ht) h y)
  have sum : (units:ℝ)≤∑i∈range g.count,(((W i).1:ℝ)+(W i).2) := by exact_mod_cast area
  rw [←hline,←hdef]
  calc
    _ ≤ step*((∑i∈range g.count,(((W i).1:ℝ)+(W i).2))/g.heightDen) := by dsimp only [step]; gcongr
    _ = step*∑i∈range g.count,(A i+C i) := by simp only [A,C,←add_div,sum_div]
    _ ≤ _ := comp

end EHP

