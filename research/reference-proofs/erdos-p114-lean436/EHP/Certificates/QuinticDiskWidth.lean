module

public import EHP.Certificates.QuinticDiskData
public import EHP.Certificates.QuinticHalfWidth
public import EHP.Certificates.QuinticQuarterAngles

@[expose] public section
noncomputable section
open Set
open scoped ENNReal
namespace EHP.Certificates.QuinticDisk

open QuinticSineGrid (angle)
open QuinticPaired (quarter quarter_valid)
open QuinticQuarter (height)

def Box.Contains (b : Box) (t s k : ℝ) : Prop :=
  t ∈ Icc (angle b.yl) (angle b.yu) ∧
    b.s.Contains (65536*s) ∧ b.k.Contains (65536*k)

theorem angle_mono : Monotone angle := by
  intro i j hij
  unfold angle
  gcongr

theorem angle_last : angle 256 = Real.pi/2 := by unfold angle; norm_num; ring

private theorem endpoint (i : ℕ) (hi : i≤256) :
    |65536*Real.sin (angle i)-(quarter i:ℝ)| ≤ 2 := by
  have h := QuinticSineGrid.sample_correct quarter quarter_valid i
  simpa only [QuinticSineGrid.sample,Nat.mod_eq_of_lt (show i<1024 by omega),ite_eq_left hi] using h

theorem arc_enclosure {l u : ℕ} (hl : l≤256) (hu : u≤256) {r : ℝ} (hr : r∈Icc (0:ℝ) 1)
    (h : r∈Icc (Real.sin (angle l)) (Real.sin (angle u))) : (arc l u).Contains (65536*r) := by
  obtain ⟨a,_⟩ := abs_le.mp (endpoint l hl)
  obtain ⟨_,b⟩ := abs_le.mp (endpoint u hu)
  simp only [arc,IntSpan.Contains,Int.cast_max,Int.cast_min,Int.cast_zero,Int.cast_sub,
    Int.cast_add,Int.cast_ofNat,max_le_iff,le_min_iff]
  exact ⟨⟨by linarith only [hr.1],by linarith only [a,h.1]⟩,
    ⟨by linarith only [hr.2],by linarith only [b,h.2]⟩⟩

private theorem sine_enclosure (l u : ℕ) (hlu : l≤u) (hu : u≤256) (t : ℝ)
    (ht : t∈Icc (angle l) (angle u)) : (arc l u).Contains (65536*Real.sin t) := by
  have hl₀ : 0≤angle l := by unfold angle; positivity
  have ht₀ := hl₀.trans ht.1
  have hu₁ : angle u ≤ Real.pi/2 := angle_last ▸ angle_mono hu
  have ht₁ := ht.2.trans hu₁
  exact arc_enclosure (hlu.trans hu) hu
    ⟨Real.sin_nonneg_of_mem_Icc ⟨ht₀,by linarith only [ht₁,Real.pi_pos]⟩,Real.sin_le_one _⟩
    ⟨Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hl₀,Real.pi_pos]) ht₁ ht.1,
     Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht₀,Real.pi_pos]) hu₁ ht.2⟩

private theorem complement (i : ℕ) (hi : i≤256) : angle (256-i)=Real.pi/2-angle i := by
  simp only [angle,Nat.cast_sub hi,Nat.cast_ofNat]
  ring

private theorem int_half {a : IntSpan} {u : ℝ} (h : a.Contains u) :
    (half a false).Contains u ∨ (half a true).Contains u := by
  by_cases q : u ≤ (((a.lo+a.hi)/2 : ℤ):ℝ)
  · exact Or.inl ⟨h.1,q⟩
  · exact Or.inr ⟨le_of_not_ge q,h.2⟩

private theorem child_contains (a : Axis) {b : Box} {t s k : ℝ} (h : b.Contains t s k) :
    (child b a false).Contains t s k ∨ (child b a true).Contains t s k := by
  obtain ⟨ht,hs,hk⟩ := h
  cases a with
  | angle =>
    by_cases q : t ≤ angle ((b.yl+b.yu)/2)
    · exact Or.inl ⟨⟨ht.1,q⟩,hs,hk⟩
    · exact Or.inr ⟨⟨le_of_not_ge q,ht.2⟩,hs,hk⟩
  | imagPart =>
    exact (int_half hs).imp (fun h' => ⟨ht,h',hk⟩) (fun h' => ⟨ht,h',hk⟩)
  | realPart =>
    exact (int_half hk).imp (fun h' => ⟨ht,hs,h'⟩) (fun h' => ⟨ht,hs,h'⟩)

/-- Every accepted leaf either lies strictly outside the coefficient disk or
certifies a lower width on both signs of the height for the two directions. -/
theorem Tree.width_lower {R : IntSpan} {q : ℕ} (tree : Tree) {b : Box}
    (ok : tree.check R q b = true) {t s k r : ℝ} (point : b.Contains t s k)
    (disk : 81*(s^2+k^2)≤169) (hr : R.Contains (65536*r)) :
    ENNReal.ofReal (height q) ≤ quinticCartesianWidth (Real.sin t) (Real.cos t) s k r +
      quinticCartesianWidth (Real.cos t) (Real.sin t) s (-k) r := by
  induction tree generalizing b with
  | outside =>
    have hn : (169:ℤ)*65536^2 < 81*(b.s.square.lo+b.k.square.lo) := of_decide_eq_true ok
    have hh : (169:ℝ)*65536^2 < 81*((b.s.square.lo:ℝ)+(b.k.square.lo:ℝ)) := by exact_mod_cast hn
    exfalso
    linarith only [hh,(IntSpan.square_mem point.2.1).1,(IntSpan.square_mem point.2.2).1,disk]
  | leaf v =>
    simp only [Tree.check,checkWitness,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
    obtain ⟨hlu,hu,hq,h₁,h₂,h₃,h₄⟩ := ok
    obtain ⟨ht,hs,hk⟩ := point
    have hl' : b.yl≤256 := by omega
    have hu' : b.yu≤256 := by omega
    have hy := sine_enclosure b.yl b.yu hlu hu' t ht
    have ht' : Real.pi/2-t ∈ Icc (QuinticSineGrid.angle (256-b.yu)) (QuinticSineGrid.angle (256-b.yl)) := by
      rw [complement _ hu',complement _ hl']
      exact ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩
    have hx := sine_enclosure (256-b.yu) (256-b.yl) (by omega) (by omega) _ ht'
    rw [Real.sin_pi_div_two_sub] at hx
    apply (ENNReal.ofReal_le_ofReal (show height q≤height v.units by unfold height; gcongr)).trans
    exact QuinticHalf.four_channel_lower v hy hx hs hk hr h₁ h₂ h₃ h₄
  | angle l r ih₁ ih₂ =>
    rcases Bool.and_eq_true_iff.mp ok with ⟨h₁,h₂⟩
    exact (child_contains .angle point).elim (ih₁ h₁) (ih₂ h₂)
  | imagPart l r ih₁ ih₂ =>
    rcases Bool.and_eq_true_iff.mp ok with ⟨h₁,h₂⟩
    exact (child_contains .imagPart point).elim (ih₁ h₁) (ih₂ h₂)
  | realPart l r ih₁ ih₂ =>
    rcases Bool.and_eq_true_iff.mp ok with ⟨h₁,h₂⟩
    exact (child_contains .realPart point).elim (ih₁ h₁) (ih₂ h₂)

end EHP.Certificates.QuinticDisk
