import Conjectures.TriangleLogSaving.Eg05.Tray

open Finset
open scoped Classical BigOperators
noncomputable section
namespace EG05.Site
open EG05.Uniform EG05.Local

variable {C B j g a k l h r : ℕ} {I : Finset ℕ} (s : Site C B)

lemma rangeX (ha : 0 < a) (ha' : a ≤ s.S) (hk : k ∈ s.mods) :
    s.S^29998 ≤ 2*s.M^3/a/k ∧ 2*s.M^3/a/k ≤ s.S^30001 := by
  rw [Nat.div_div_eq_div_mul,s.Mpow,←pow_mul]
  constructor
  · rw [Nat.le_div_iff_mul_le (Nat.mul_pos ha (s.moduli.prime k hk).pos)]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha' ((s.mod_size hk).2.1.trans s.kS))).trans
    exact le_trans (le_of_eq (show s.S^29998*(s.S*s.S) = s.S^(10000*3) by ring))
      (Nat.le_mul_of_pos_left _ (by decide))
  · exact (Nat.div_le_self ..).trans (s.regime.grow (by decide) (by decide))

lemma source (m : Middle s.S I l h) (hk : k ∈ s.mods)
    (hj : 1 ≤ j) (hj' : j ≤ 4) (hg : 1000 ≤ g)
    (hr : 1 ≤ r) (hr' : r ≤ 60)
    (hl : 30001 ≤ l+g+r*6) (hh : h+g+1+r*5 ≤ 29998) :
    Source s.M s.W C k (s.tray j g I).u (s.tray j g I).den := by
  refine ⟨(s.mod_size hk).2.2.pos,?_,fun _ ha => (mem_primeBand.mp ha).2.2,?_,
    s.S^r,s.wz.trans (s.zS.trans (Nat.le_pow hr)),?_⟩
  · intro b hb
    obtain ⟨h₁,h₂,_⟩ := s.den_info m hb
    refine ⟨(pow_pos s.sp _).trans_le h₁,h₂.trans ?_⟩
    rw [s.Mpow,←pow_mul]
    exact s.regime.pow (by omega)
  · intro a ha
    obtain ⟨h₁,h₂,_⟩ := s.u_bounds hj hj' ha
    exact ⟨s.wz.trans h₁.le,(Nat.pow_le_pow_left h₂ C).trans (s.zy.2.trans s.sM)⟩
  · intro a ha
    obtain ⟨_,h₂,hp⟩ := s.u_bounds hj hj' ha
    obtain ⟨hx,hy⟩ := s.rangeX hp.pos (h₂.trans s.zy.1) hk
    refine ⟨s.regime.two.trans (Nat.le_pow hr),?_,?_,?_,?_⟩
    · rw [←pow_mul]
      exact (s.regime.pow (by omega)).trans hx
    · intro b hb
      apply hy.trans
      apply le_trans _ (Nat.mul_le_mul_right _ (s.den_info m hb).1)
      rw [←pow_mul,←pow_add]
      exact s.regime.pow hl
    · intro b hb
      apply le_trans (Nat.mul_le_mul_right _ (s.den_info m hb).2.1)
      rw [←pow_mul,←pow_add]
      exact (s.regime.pow hh).trans hx
    · intro b hb p hp hd
      rw [←pow_mul]
      exact (s.regime.pow (by omega)).trans ((s.den_info m hb).2.2 p hp hd)

lemma setup (hk : k ∈ s.mods) : Setup s.menu s.M s.P s.W C k := by
  refine ⟨s.source (r:=12) s.middleNegative hk (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
    s.source (r:=60) s.middleNegative hk (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
    s.source (r:=12) s.middlePositive hk (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),
    s.source (r:=60) s.middlePositive hk (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide),?_⟩
  intro a ha b hb c hc d hd
  obtain ⟨hk₁,hk₂,hkp⟩ := s.mod_size hk
  obtain ⟨ha₁,ha₂,hap⟩ := mem_primeBand.mp ha
  obtain ⟨hb₁,hb₂,hbp⟩ := mem_primeBand.mp hb
  obtain ⟨hc₁,hc₂,hcp⟩ := mem_primeBand.mp hc
  obtain ⟨hd₁,hd₂,hdp⟩ := mem_primeBand.mp hd
  rw [pow_one] at ha₁
  have hk₃ := hk₂.trans (s.kW.trans s.wZ)
  have hak := hk₃.trans_lt ha₁
  have hab := ha₂.trans_lt hb₁
  have hbc := hb₂.trans_lt hc₁
  have hcd := hc₂.trans_lt hd₁
  have hd' := hd₂.trans s.zy.1
  have hc' := hcd.le.trans hd'
  have hb' := hbc.le.trans hc'
  have ha' := hab.le.trans hb'
  have hk' := hak.le.trans ha'
  refine ⟨⟨(show 8 ≤ s.K by have := s.wide; have := s.yK; omega).trans_lt hk₁,hkp,hap,hbp,
    hcp,hdp,hak,hab,hbc,hcd⟩,?_⟩
  have h₈ : 8 ≤ s.S := le_trans (by decide) s.regime.large
  unfold combined
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul h₈ hk') ha') hb') hc') hd').trans
  rw [s.Ppow,←pow_mul]
  exact (le_of_eq (show s.S*s.S*s.S*s.S*s.S*s.S = s.S^6 by ring)).trans
    (s.regime.pow (by decide))

end EG05.Site
end
