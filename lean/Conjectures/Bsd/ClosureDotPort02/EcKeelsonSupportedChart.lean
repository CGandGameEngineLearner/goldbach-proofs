import Conjectures.Bsd.ClosureDotPort02.EcKeelsonPairChart
import Conjectures.Bsd.ClosureDotPort02.NSASequencesPure

/- SPDX-License-Identifier: Apache-2.0
   Actual finite chart identities from Keelson/Helm, openai/math
   25d68c071b4859f800ddbe07a3d51f37830104d2, blob
   618d18d1bd86661ce92e8caa4674cc3304a04697, lines 53–87.
   Transport the selected ordinary chart through actual fixed-type representatives. -/
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix

structure FinitePairChartData where
  g : GL (Fin 2) ℝ
  a : Fin 2 → ℝ
  b : Fin 2 → ℝ

/-- The determinant-one chart and its exact squared and midpoint identities. -/
def FinitePairChartData.Valid (D : FinitePairChartData) (p q : SPD (Fin 2)) : Prop :=
  D.g.val.det = 1 ∧ p = flat D.g D.a ∧ q = flat D.g D.b ∧
  D.a 1 = 0 ∧ D.a 0 = p.logdet ∧
  p.dsq q = (D.b 0 - D.a 0)^2 + (D.b 1 - D.a 1)^2 ∧
  p.chord q (1/2) = flat D.g (fun i => (D.a i + D.b i)/2)

theorem finite_pair_chart_exists (p q : SPD (Fin 2)) :
    ∃ D : FinitePairChartData, D.Valid p q := by
  obtain ⟨g,a,b,hd,hp,hq,ha⟩ := pair_chart p q
  have hlog : a 0 = p.logdet := by
    rw [hp,logdet_flat,hd,Fin.sum_univ_two,ha,Real.log_one] <;> ring
  have hsep : p.dsq q = (b 0-a 0)^2+(b 1-a 1)^2 := by
    rw [hp,hq,dsq_flat,Fin.sum_univ_two]
  have hmid : p.chord q (1/2) = flat g (fun i => (a i+b i)/2) := by
    rw [hp,hq,chord_flat]
    congr 1
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  exact ⟨⟨g,a,b⟩,hd,hp,hq,ha,hlog,hsep,hmid⟩

def finitePairChart (p q : SPD (Fin 2)) : FinitePairChartData :=
  Classical.choose (finite_pair_chart_exists p q)

theorem finitePairChart_valid (p q : SPD (Fin 2)) : (finitePairChart p q).Valid p q :=
  Classical.choose_spec (finite_pair_chart_exists p q)

end OAI.NumberTheory.RankCircuits.SPD

namespace OAI.NumberTheory.RankCircuits.NSA
open Filter Matrix ShelfModel Transfer

/-- The same chosen finite chart on the supported pair of SPD rows. -/
def supportedPairChart (p q : Hy (SPD (Fin 2))) : Hy SPD.FinitePairChartData :=
  Lift.map₂ SPD.finitePairChart p q

def supportedPairChartLaw (p q : Hy (SPD (Fin 2)))
    (D : Hy SPD.FinitePairChartData) : Prop :=
  Truth (Lift.map₂
    (fun (pq : SPD (Fin 2) × SPD (Fin 2)) (d : SPD.FinitePairChartData) =>
      d.Valid pq.1 pq.2) (Lift.map₂ Prod.mk p q) D)

theorem supportedPairChart_rep {j : Stage} {p q : Hy (SPD (Fin 2))}
    {a b : Sample → SPD (Fin 2)} (ha : Rep j p a) (hb : Rep j q b) :
    Rep j (supportedPairChart p q)
      (fun i => SPD.finitePairChart (a i) (b i)) :=
  Lift.rep_map₂ SPD.finitePairChart ha hb

theorem supportedPairChart_valid (p q : Hy (SPD (Fin 2))) :
    supportedPairChartLaw p q (supportedPairChart p q) := by
  obtain ⟨j,a,b,ha,hb⟩ := pair_rep_hy p q
  have hp := Lift.rep_map₂ Prod.mk ha hb
  have hD := supportedPairChart_rep ha hb
  unfold supportedPairChartLaw
  have h := Lift.rep_map₂
    (fun (pq : SPD (Fin 2) × SPD (Fin 2)) (d : SPD.FinitePairChartData) =>
      d.Valid pq.1 pq.2) hp hD
  exact (truth_rep h).mpr
    (Filter.Eventually.of_forall (fun i => SPD.finitePairChart_valid (a i) (b i)))

theorem supportedPairChart_components {j : Stage} {p q : Hy (SPD (Fin 2))}
    {a b : Sample → SPD (Fin 2)} (ha : Rep j p a) (hb : Rep j q b) :
    Rep j (Lift.map SPD.FinitePairChartData.g (supportedPairChart p q))
      (fun i => (SPD.finitePairChart (a i) (b i)).g) ∧
    Rep j (Lift.map SPD.FinitePairChartData.a (supportedPairChart p q))
      (fun i => (SPD.finitePairChart (a i) (b i)).a) ∧
    Rep j (Lift.map SPD.FinitePairChartData.b (supportedPairChart p q))
      (fun i => (SPD.finitePairChart (a i) (b i)).b) := by
  have h := supportedPairChart_rep ha hb
  exact ⟨Lift.rep_map _ h,Lift.rep_map _ h,Lift.rep_map _ h⟩

end OAI.NumberTheory.RankCircuits.NSA
