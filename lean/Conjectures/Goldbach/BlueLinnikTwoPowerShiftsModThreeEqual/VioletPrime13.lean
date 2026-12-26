import Conjectures.Goldbach.BlueLinnikTwoPowerShiftsModThreeEqual.VioletProjection
-- SPDX-License-Identifier: Apache-2.0

/- Yrun13 -/
section
namespace Linnik2.Meranti.Violet
noncomputable section
theorem period13 : Aligned 13 12 := by
  constructor <;> decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem verifiedRows13 :
((((((Interval 13 12 0 1 (1166827030634195205488640000)) ∧
(Interval 13 12 1 1 (-809012236175106648393646080))) ∧
((Interval 13 12 2 1 (772085818717576169584066560)) ∧
(Interval 13 12 3 1 (200430706392247953386373120)))) ∧
(((Interval 13 12 4 1 (68443651079764128143769600)) ∧
(Interval 13 12 5 1 (-350811387432298187398840320))) ∧
((Interval 13 12 6 1 (589759584207635623182336000)) ∧
((Interval 13 12 7 1 (69738369916357549322403840)) ∧
(Interval 13 12 8 1 (64039531483822142584258560)))))) ∧
((((Interval 13 12 9 1 (32587755362710106312540160)) ∧
(Interval 13 12 10 1 (-77694228093548548325376000))) ∧
((Interval 13 12 11 1 (229098349988045823682805760)) ∧
(Interval 13 12 12 1 (-4137074644335779874078720)))) ∧
(((Interval 13 12 13 1 (-3311244091604098571304960)) ∧
(Interval 13 12 14 1 (-4076708612997091814277120))) ∧
((Interval 13 12 15 1 (16281789868186104055726080)) ∧
((Interval 13 12 16 1 (19725824199733257783214080)) ∧
(Interval 13 12 17 1 (21774371529291824155852800))))))) ∧
(((((Interval 13 12 18 1 (87719631470192605286891520)) ∧
(Interval 13 12 19 1 (16405855226783193303613440))) ∧
((Interval 13 12 20 1 (39753749369591398787973120)) ∧
(Interval 13 12 21 1 (-4152252824396406215147520)))) ∧
(((Interval 13 12 22 1 (17837262907132153430016000)) ∧
(Interval 13 12 23 1 (-316721047725599280039198720))) ∧
((Interval 13 12 24 1 (-3565876143363586711879680)) ∧
((Interval 13 12 25 1 (-3685447458354416509255680)) ∧
(Interval 13 12 26 1 (15340851710556736554270720)))))) ∧
((((Interval 13 12 27 1 (-190138832314522960574545920)) ∧
(Interval 13 12 28 1 (-4531181236150231168450560))) ∧
((Interval 13 12 29 1 (16785816619509631502254080)) ∧
(Interval 13 12 30 1 (33810650221544019842826240)))) ∧
(((Interval 13 12 31 1 (22503779535936012649758720)) ∧
(Interval 13 12 32 1 (42636638033980294000803840))) ∧
((Interval 13 12 33 1 (16726901251163012475125760)) ∧
((Interval 13 12 34 1 (-1393616189107843041853440)) ∧
(Interval 13 12 35 1 (-118405625072488768685998080)))))))) :=
⟨⟨⟨⟨⟨(ticket 13 12 0 (1166827030634195205488640000) (by decide +kernel)),
(ticket 13 12 1 (-809012236175106648393646080) (by decide +kernel))⟩,
⟨(ticket 13 12 2 (772085818717576169584066560) (by decide +kernel)),
(ticket 13 12 3 (200430706392247953386373120) (by decide +kernel))⟩⟩,
⟨⟨(ticket 13 12 4 (68443651079764128143769600) (by decide +kernel)),
(ticket 13 12 5 (-350811387432298187398840320) (by decide +kernel))⟩,
⟨(ticket 13 12 6 (589759584207635623182336000) (by decide +kernel)),
⟨(ticket 13 12 7 (69738369916357549322403840) (by decide +kernel)),
(ticket 13 12 8 (64039531483822142584258560) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(ticket 13 12 9 (32587755362710106312540160) (by decide +kernel)),
(ticket 13 12 10 (-77694228093548548325376000) (by decide +kernel))⟩,
⟨(ticket 13 12 11 (229098349988045823682805760) (by decide +kernel)),
(ticket 13 12 12 (-4137074644335779874078720) (by decide +kernel))⟩⟩,
⟨⟨(ticket 13 12 13 (-3311244091604098571304960) (by decide +kernel)),
(ticket 13 12 14 (-4076708612997091814277120) (by decide +kernel))⟩,
⟨(ticket 13 12 15 (16281789868186104055726080) (by decide +kernel)),
⟨(ticket 13 12 16 (19725824199733257783214080) (by decide +kernel)),
(ticket 13 12 17 (21774371529291824155852800) (by decide +kernel))⟩⟩⟩⟩⟩,
⟨⟨⟨⟨(ticket 13 12 18 (87719631470192605286891520) (by decide +kernel)),
(ticket 13 12 19 (16405855226783193303613440) (by decide +kernel))⟩,
⟨(ticket 13 12 20 (39753749369591398787973120) (by decide +kernel)),
(ticket 13 12 21 (-4152252824396406215147520) (by decide +kernel))⟩⟩,
⟨⟨(ticket 13 12 22 (17837262907132153430016000) (by decide +kernel)),
(ticket 13 12 23 (-316721047725599280039198720) (by decide +kernel))⟩,
⟨(ticket 13 12 24 (-3565876143363586711879680) (by decide +kernel)),
⟨(ticket 13 12 25 (-3685447458354416509255680) (by decide +kernel)),
(ticket 13 12 26 (15340851710556736554270720) (by decide +kernel))⟩⟩⟩⟩,
⟨⟨⟨(ticket 13 12 27 (-190138832314522960574545920) (by decide +kernel)),
(ticket 13 12 28 (-4531181236150231168450560) (by decide +kernel))⟩,
⟨(ticket 13 12 29 (16785816619509631502254080) (by decide +kernel)),
(ticket 13 12 30 (33810650221544019842826240) (by decide +kernel))⟩⟩,
⟨⟨(ticket 13 12 31 (22503779535936012649758720) (by decide +kernel)),
(ticket 13 12 32 (42636638033980294000803840) (by decide +kernel))⟩,
⟨(ticket 13 12 33 (16726901251163012475125760) (by decide +kernel)),
⟨(ticket 13 12 34 (-1393616189107843041853440) (by decide +kernel)),
(ticket 13 12 35 (-118405625072488768685998080) (by decide +kernel))⟩⟩⟩⟩⟩⟩

theorem row13_0 : Interval 13 12 0 1 (1166827030634195205488640000) := verifiedRows13.1.1.1.1.1
theorem row13_1 : Interval 13 12 1 1 (-809012236175106648393646080) := verifiedRows13.1.1.1.1.2
theorem row13_2 : Interval 13 12 2 1 (772085818717576169584066560) := verifiedRows13.1.1.1.2.1
theorem row13_3 : Interval 13 12 3 1 (200430706392247953386373120) := verifiedRows13.1.1.1.2.2
theorem row13_4 : Interval 13 12 4 1 (68443651079764128143769600) := verifiedRows13.1.1.2.1.1
theorem row13_5 : Interval 13 12 5 1 (-350811387432298187398840320) := verifiedRows13.1.1.2.1.2
theorem row13_6 : Interval 13 12 6 1 (589759584207635623182336000) := verifiedRows13.1.1.2.2.1
theorem row13_7 : Interval 13 12 7 1 (69738369916357549322403840) := verifiedRows13.1.1.2.2.2.1
theorem row13_8 : Interval 13 12 8 1 (64039531483822142584258560) := verifiedRows13.1.1.2.2.2.2
theorem row13_9 : Interval 13 12 9 1 (32587755362710106312540160) := verifiedRows13.1.2.1.1.1
theorem row13_10 : Interval 13 12 10 1 (-77694228093548548325376000) := verifiedRows13.1.2.1.1.2
theorem row13_11 : Interval 13 12 11 1 (229098349988045823682805760) := verifiedRows13.1.2.1.2.1
theorem row13_12 : Interval 13 12 12 1 (-4137074644335779874078720) := verifiedRows13.1.2.1.2.2
theorem row13_13 : Interval 13 12 13 1 (-3311244091604098571304960) := verifiedRows13.1.2.2.1.1
theorem row13_14 : Interval 13 12 14 1 (-4076708612997091814277120) := verifiedRows13.1.2.2.1.2
theorem row13_15 : Interval 13 12 15 1 (16281789868186104055726080) := verifiedRows13.1.2.2.2.1
theorem row13_16 : Interval 13 12 16 1 (19725824199733257783214080) := verifiedRows13.1.2.2.2.2.1
theorem row13_17 : Interval 13 12 17 1 (21774371529291824155852800) := verifiedRows13.1.2.2.2.2.2
theorem row13_18 : Interval 13 12 18 1 (87719631470192605286891520) := verifiedRows13.2.1.1.1.1
theorem row13_19 : Interval 13 12 19 1 (16405855226783193303613440) := verifiedRows13.2.1.1.1.2
theorem row13_20 : Interval 13 12 20 1 (39753749369591398787973120) := verifiedRows13.2.1.1.2.1
theorem row13_21 : Interval 13 12 21 1 (-4152252824396406215147520) := verifiedRows13.2.1.1.2.2
theorem row13_22 : Interval 13 12 22 1 (17837262907132153430016000) := verifiedRows13.2.1.2.1.1
theorem row13_23 : Interval 13 12 23 1 (-316721047725599280039198720) := verifiedRows13.2.1.2.1.2
theorem row13_24 : Interval 13 12 24 1 (-3565876143363586711879680) := verifiedRows13.2.1.2.2.1
theorem row13_25 : Interval 13 12 25 1 (-3685447458354416509255680) := verifiedRows13.2.1.2.2.2.1
theorem row13_26 : Interval 13 12 26 1 (15340851710556736554270720) := verifiedRows13.2.1.2.2.2.2
theorem row13_27 : Interval 13 12 27 1 (-190138832314522960574545920) := verifiedRows13.2.2.1.1.1
theorem row13_28 : Interval 13 12 28 1 (-4531181236150231168450560) := verifiedRows13.2.2.1.1.2
theorem row13_29 : Interval 13 12 29 1 (16785816619509631502254080) := verifiedRows13.2.2.1.2.1
theorem row13_30 : Interval 13 12 30 1 (33810650221544019842826240) := verifiedRows13.2.2.1.2.2
theorem row13_31 : Interval 13 12 31 1 (22503779535936012649758720) := verifiedRows13.2.2.2.1.1
theorem row13_32 : Interval 13 12 32 1 (42636638033980294000803840) := verifiedRows13.2.2.2.1.2
theorem row13_33 : Interval 13 12 33 1 (16726901251163012475125760) := verifiedRows13.2.2.2.2.1
theorem row13_34 : Interval 13 12 34 1 (-1393616189107843041853440) := verifiedRows13.2.2.2.2.2.1
theorem row13_35 : Interval 13 12 35 1 (-118405625072488768685998080) := verifiedRows13.2.2.2.2.2.2
theorem amount13 : Interval 13 12 0 36 1668677161712081098191667200 :=
  (stackTickets (stackTickets (stackTickets (stackTickets (stackTickets row13_0 row13_1) (stackTickets row13_2 row13_3)) (stackTickets (stackTickets row13_4 row13_5) (stackTickets row13_6 (stackTickets row13_7 row13_8)))) (stackTickets (stackTickets (stackTickets row13_9 row13_10) (stackTickets row13_11 row13_12)) (stackTickets (stackTickets row13_13 row13_14) (stackTickets row13_15 (stackTickets row13_16 row13_17))))) (stackTickets (stackTickets (stackTickets (stackTickets row13_18 row13_19) (stackTickets row13_20 row13_21)) (stackTickets (stackTickets row13_22 row13_23) (stackTickets row13_24 (stackTickets row13_25 row13_26)))) (stackTickets (stackTickets (stackTickets row13_27 row13_28) (stackTickets row13_29 row13_30)) (stackTickets (stackTickets row13_31 row13_32) (stackTickets row13_33 (stackTickets row13_34 row13_35))))))

end
end Linnik2.Meranti.Violet
end
