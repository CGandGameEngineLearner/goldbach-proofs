import Conjectures.Goldbach.F8Direct.FixedExpKernel
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs00
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs01
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs02
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs03

namespace F8Direct.FixedExpBase
open FixedPoint FixedExp

theorem expBase1 : Contains FixedConstants.scale ⟨281474976710656, 281474976710656⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨281474976710656, 281474976710656⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1 (by decide :
    checkBase ⟨0, 0⟩ ⟨281474976710656, 281474976710656⟩ ⟨281474976710656, 281474976710656⟩ = true)

theorem expBase2 : Contains FixedConstants.scale ⟨279197867342807, 279197867356551⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (2 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨276939179602108, 276939179629375⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (2 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log2 (by decide :
    checkBase ⟨195103585913447, 195103587095643⟩ ⟨279197867342807, 279197867356551⟩ ⟨276939179602108, 276939179629375⟩ = true)

theorem expBase4 : Contains FixedConstants.scale ⟨276939179602104, 276939179629375⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (4 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨272476474090007, 272476474143671⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (4 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log4 (by decide :
    checkBase ⟨390207171826894, 390207174191286⟩ ⟨276939179602104, 276939179629375⟩ ⟨272476474090007, 272476474143671⟩ = true)

theorem expBase5 : Contains FixedConstants.scale ⟨276215939799391, 276215939813653⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (5 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨271055161957394, 271055161985386⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (5 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log5 (by decide :
    checkBase ⟨453016498299126, 453016499537622⟩ ⟨276215939799391, 276215939813653⟩ ⟨271055161957394, 271055161985386⟩ = true)

theorem expBase7 : Contains FixedConstants.scale ⟨275128955367364, 275128955382252⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (7 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨268926008862766, 268926008891872⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (7 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log7 (by decide :
    checkBase ⟨547725013237109, 547725014531901⟩ ⟨275128955367364, 275128955382252⟩ ⟨268926008862766, 268926008891872⟩ = true)

theorem expBase8 : Contains FixedConstants.scale ⟨274698764459038, 274698764499683⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (8 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨268085682347852, 268085682427186⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (8 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log8 (by decide :
    checkBase ⟨585310757740341, 585310761286929⟩ ⟨274698764459038, 274698764499683⟩ ⟨268085682347852, 268085682427186⟩ = true)

theorem expBase10 : Contains FixedConstants.scale ⟨273981375606674, 273981375634439⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (10 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨266687273790912, 266687273844964⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (10 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log10 (by decide :
    checkBase ⟨648120084212573, 648120086633265⟩ ⟨273981375606674, 273981375634439⟩ ⟨266687273790912, 266687273844964⟩ = true)

theorem expBase11 : Contains FixedConstants.scale ⟨273675532216513, 273675532232102⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (11 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨266092204036253, 266092204066568⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (11 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log11 (by decide :
    checkBase ⟨674947515400924, 674947516752012⟩ ⟨273675532216513, 273675532232102⟩ ⟨266092204036253, 266092204066568⟩ = true)

theorem expBase13 : Contains FixedConstants.scale ⟨273140291273023, 273140291288679⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (13 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨265052402130236, 265052402160622⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (13 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log13 (by decide :
    checkBase ⟨721969059977470, 721969061328558⟩ ⟨273140291273023, 273140291288679⟩ ⟨265052402130236, 265052402160622⟩ = true)

theorem expBase14 : Contains FixedConstants.scale ⟨272903184788981, 272903184817468⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (14 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨264592430695986, 264592430751226⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (14 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log14 (by decide :
    checkBase ⟨742828599150556, 742828601627544⟩ ⟨272903184788981, 272903184817468⟩ ⟨264592430695986, 264592430751226⟩ = true)

theorem expBase16 : Contains FixedConstants.scale ⟨272476474089564, 272476474143671⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (16 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨263765645528767, 263765645633522⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (16 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log16 (by decide :
    checkBase ⟨780414343653788, 780414348382572⟩ ⟨272476474089564, 272476474143671⟩ ⟨263765645528767, 263765645633522⟩ = true)

theorem expBase17 : Contains FixedConstants.scale ⟨272282963365561, 272282963381403⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (17 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨263391129845769, 263391129876420⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (17 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log17 (by decide :
    checkBase ⟨797478659356508, 797478660707596⟩ ⟨272282963365561, 272282963381403⟩ ⟨263391129845769, 263391129876420⟩ = true)

theorem expBase19 : Contains FixedConstants.scale ⟨271928294024599, 271928294040557⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (19 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨262705402644516, 262705402675350⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (19 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log19 (by decide :
    checkBase ⟨828785892408788, 828785893759876⟩ ⟨271928294024599, 271928294040557⟩ ⟨262705402644516, 262705402675350⟩ = true)

theorem expBase20 : Contains FixedConstants.scale ⟨271764888853701, 271764888895200⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (20 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨262389771470113, 262389771550248⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (20 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log20 (by decide :
    checkBase ⟨843223670126020, 843223673728908⟩ ⟨271764888853701, 271764888895200⟩ ⟨262389771470113, 262389771550248⟩ = true)

theorem expBase22 : Contains FixedConstants.scale ⟨271461519711255, 271461519740771⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (22 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨261804290900414, 261804290957347⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (22 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log22 (by decide :
    checkBase ⟨870051101314371, 870051103847655⟩ ⟨271461519711255, 271461519740771⟩ ⟨261804290900414, 261804290957347⟩ = true)

theorem expBase23 : Contains FixedConstants.scale ⟨271320147054183, 271320147071045⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (23 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨261531675240801, 261531675273309⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (23 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log23 (by decide :
    checkBase ⟨882563160700925, 882563162108309⟩ ⟨271320147054183, 271320147071045⟩ ⟨261531675240801, 261531675273309⟩ = true)

theorem expBase25 : Contains FixedConstants.scale ⟨271055161956309, 271055161985390⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (25 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨261021074348238, 261021074404248⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (25 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log25 (by decide :
    checkBase ⟨906032996598252, 906032999075244⟩ ⟨271055161956309, 271055161985390⟩ ⟨261021074348238, 261021074404248⟩ = true)

theorem expBase26 : Contains FixedConstants.scale ⟨270930608822663, 270930608852451⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (26 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨260781244765762, 260781244823107⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (26 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log26 (by decide :
    checkBase ⟨917072645890917, 917072648424201⟩ ⟨270930608822663, 270930608852451⟩ ⟨260781244765762, 260781244823107⟩ = true)

theorem expBase28 : Contains FixedConstants.scale ⟨270695420510418, 270695420553045⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (28 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨260328685489639, 260328685571629⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (28 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log28 (by decide :
    checkBase ⟨937932185064003, 937932188723187⟩ ⟨270695420510418, 270695420553045⟩ ⟨260328685489639, 260328685571629⟩ = true)

theorem expBase29 : Contains FixedConstants.scale ⟨270584126303774, 270584126321107⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (29 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨260114665478201, 260114665511526⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (29 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log29 (by decide :
    checkBase ⟨947809514616527, 947809516023911⟩ ⟨270584126303774, 270584126321107⟩ ⟨260114665478201, 260114665511526⟩ = true)

theorem expBase31 : Contains FixedConstants.scale ⟨270372736724077, 270372736741582⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (31 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨259708403275976, 259708403309606⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (31 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log31 (by decide :
    checkBase ⟨966581467700341, 966581469107725⟩ ⟨270372736724077, 270372736741582⟩ ⟨259708403275976, 259708403309606⟩ = true)

theorem expBase32 : Contains FixedConstants.scale ⟨270272161865149, 270272161933417⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (32 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨259515223459279, 259515223590382⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (32 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log32 (by decide :
    checkBase ⟨975517929567235, 975517935478215⟩ ⟨270272161865149, 270272161933417⟩ ⟨259515223459279, 259515223590382⟩ = true)

theorem expBase34 : Contains FixedConstants.scale ⟨270080216626829, 270080216657263⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (34 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨259146742867226, 259146742925631⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (34 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log34 (by decide :
    checkBase ⟨992582245269955, 992582247803239⟩ ⟨270080216626829, 270080216657263⟩ ⟨259146742867226, 259146742925631⟩ = true)

theorem expBase35 : Contains FixedConstants.scale ⟨269988486580065, 269988486610587⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (35 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨258970739557873, 258970739616427⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (35 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log35 (by decide :
    checkBase ⟨1000741511536235, 1000741514069523⟩ ⟨269988486580065, 269988486610587⟩ ⟨258970739557873, 258970739616427⟩ = true)

theorem expBase37 : Contains FixedConstants.scale ⟨269812724836710, 269812724854765⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (37 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨258633670866750, 258633670901365⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (37 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log37 (by decide :
    checkBase ⟨1016383034658819, 1016383036066205⟩ ⟨269812724836710, 269812724854765⟩ ⟨258633670866750, 258633670901365⟩ = true)

theorem expBase38 : Contains FixedConstants.scale ⟨269728416531348, 269728416562144⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (38 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨258472065739952, 258472065798975⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (38 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log38 (by decide :
    checkBase ⟨1023889478322235, 1023889480855519⟩ ⟨269728416531348, 269728416562144⟩ ⟨258472065739952, 258472065798975⟩ = true)

theorem expBase40 : Contains FixedConstants.scale ⟨269566333294686, 269566333350941⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (40 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨258161520768644, 258161520876395⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (40 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log40 (by decide :
    checkBase ⟨1038327256039467, 1038327260824551⟩ ⟨269566333294686, 269566333350941⟩ ⟨258161520768644, 258161520876395⟩ = true)

theorem expBase41 : Contains FixedConstants.scale ⟨269488341117357, 269488341135805⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (41 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨258012157410494, 258012157445819⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (41 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log41 (by decide :
    checkBase ⟨1045277610282065, 1045277611689449⟩ ⟨269488341117357, 269488341135805⟩ ⟨258012157410494, 258012157445819⟩ = true)

theorem expBase43 : Contains FixedConstants.scale ⟨269337970538572, 269337970557853⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (43 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨257724303671966, 257724303708866⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (43 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log43 (by decide :
    checkBase ⟨1058683714262106, 1058683715725786⟩ ⟨269337970538572, 269337970557853⟩ ⟨257724303671966, 257724303708866⟩ = true)

theorem expBase44 : Contains FixedConstants.scale ⟨269265418383334, 269265418427962⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (44 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨257585474859751, 257585474945137⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (44 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log44 (by decide :
    checkBase ⟨1065154687227818, 1065154690943298⟩ ⟨269265418383334, 269265418427962⟩ ⟨257585474859751, 257585474945137⟩ = true)

theorem expBase46 : Contains FixedConstants.scale ⟨269125189419272, 269125189451477⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (46 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨257317252234511, 257317252296096⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (46 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log46 (by decide :
    checkBase ⟨1077666746614372, 1077666749203952⟩ ⟨269125189419272, 269125189451477⟩ ⟨257317252234511, 257317252296096⟩ = true)

theorem expBase47 : Contains FixedConstants.scale ⟨269057371469201, 269057371488896⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (47 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨257187583734419, 257187583772072⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (47 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log47 (by decide :
    checkBase ⟨1083720205789478, 1083720207253160⟩ ⟨269057371469201, 269057371488896⟩ ⟨257187583734419, 257187583772072⟩ = true)

theorem expBase49 : Contains FixedConstants.scale ⟨268926008859379, 268926008891893⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (49 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨256936510258167, 256936510320296⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (49 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log49 (by decide :
    checkBase ⟨1095450026474218, 1095450029063802⟩ ⟨268926008859379, 268926008891893⟩ ⟨256936510258167, 256936510320296⟩ = true)

theorem expBase50 : Contains FixedConstants.scale ⟨268862348028730, 268862348073321⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (50 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨256814879362543, 256814879447730⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (50 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log50 (by decide :
    checkBase ⟨1101136582511699, 1101136586170887⟩ ⟨268862348028730, 268862348073321⟩ ⟨256814879362543, 256814879447730⟩ = true)

theorem expBase52 : Contains FixedConstants.scale ⟨268738802519533, 268738802564959⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (52 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨256578914486853, 256578914573595⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (52 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log52 (by decide :
    checkBase ⟨1112176231804364, 1112176235519844⟩ ⟨268738802519533, 268738802564959⟩ ⟨256578914486853, 256578914573595⟩ = true)

theorem expBase53 : Contains FixedConstants.scale ⟨268678821073233, 268678821093574⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (53 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨256464392454711, 256464392493544⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (53 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log53 (by decide :
    checkBase ⟨1117537823166016, 1117537824629696⟩ ⟨268678821073233, 268678821093574⟩ ⟨256464392454711, 256464392493544⟩ = true)

theorem expBase55 : Contains FixedConstants.scale ⟨268562218970800, 268562219003950⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (55 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨256241838267072, 256241838330332⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (55 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log55 (by decide :
    checkBase ⟨1127964013700050, 1127964016289634⟩ ⟨268562218970800, 268562219003950⟩ ⟨256241838267072, 256241838330332⟩ = true)

theorem expBase56 : Contains FixedConstants.scale ⟨268505516861077, 268505516919507⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (56 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨256133647926170, 256133648037646⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (56 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log56 (by decide :
    checkBase ⟨1133035770977450, 1133035775818830⟩ ⟨268505516861077, 268505516919507⟩ ⟨256133647926170, 256133648037646⟩ = true)

theorem expBase58 : Contains FixedConstants.scale ⟨268395123015254, 268395123048730⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (58 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨255923076716063, 255923076779905⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (58 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log58 (by decide :
    checkBase ⟨1142913100529974, 1142913103119554⟩ ⟨268395123015254, 268395123048730⟩ ⟨255923076716063, 255923076779905⟩ = true)

theorem expBase59 : Contains FixedConstants.scale ⟨268341362048510, 268341362069517⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (59 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨255820561484830, 255820561524884⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (59 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log59 (by decide :
    checkBase ⟨1147724756324616, 1147724757788296⟩ ⟨268341362048510, 268341362069517⟩ ⟨255820561484830, 255820561524884⟩ = true)

theorem expBase61 : Contains FixedConstants.scale ⟨268236551970422, 268236551991656⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (61 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨255620761226470, 255620761266941⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (61 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log61 (by decide :
    checkBase ⟨1157108124443052, 1157108125906732⟩ ⟨268236551970422, 268236551991656⟩ ⟨255620761226470, 255620761266941⟩ = true)

theorem expBase62 : Contains FixedConstants.scale ⟨268185443559557, 268185443593477⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (62 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨255523361180239, 255523361244877⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (62 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log62 (by decide :
    checkBase ⟨1161685053613788, 1161685056203368⟩ ⟨268185443559557, 268185443593477⟩ ⟨255523361180239, 255523361244877⟩ = true)

theorem expBase64 : Contains FixedConstants.scale ⟨268085682342809, 268085682427219⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (64 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨255333294337878, 255333294498669⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (64 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log64 (by decide :
    checkBase ⟨1170621515480682, 1170621522573858⟩ ⟨268085682342809, 268085682427219⟩ ⟨255333294337878, 255333294498669⟩ = true)

theorem expBase65 : Contains FixedConstants.scale ⟨268036978389022, 268036978423279⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (65 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨255240528389027, 255240528454271⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (65 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log65 (by decide :
    checkBase ⟨1174985558276596, 1174985560866180⟩ ⟨268036978389022, 268036978423279⟩ ⟨255240528389027, 255240528454271⟩ = true)

theorem expBase67 : Contains FixedConstants.scale ⟨267941804425350, 267941804447276⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (67 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨255059300111470, 255059300153215⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (67 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log67 (by decide :
    checkBase ⟨1183515756382964, 1183515757846644⟩ ⟨267941804425350, 267941804447276⟩ ⟨255059300111470, 255059300153215⟩ = true)

theorem expBase68 : Contains FixedConstants.scale ⟨267895289925369, 267895289972526⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (68 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨254970751584684, 254970751674449⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (68 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log68 (by decide :
    checkBase ⟨1187685831183402, 1187685834898882⟩ ⟨267895289925369, 267895289972526⟩ ⟨254970751584684, 254970751674449⟩ = true)

theorem expBase70 : Contains FixedConstants.scale ⟨267804301966983, 267804302014366⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (70 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨254797584460757, 254797584550921⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (70 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log70 (by decide :
    checkBase ⟨1195845097449682, 1195845101165166⟩ ⟨267804301966983, 267804302014366⟩ ⟨254797584460757, 254797584550921⟩ = true)

theorem expBase71 : Contains FixedConstants.scale ⟨267759789589947, 267759789612339⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (71 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨254712890499507, 254712890542110⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (71 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log71 (by decide :
    checkBase ⟨1199837718379612, 1199837719843292⟩ ⟨267759789589947, 267759789612339⟩ ⟨254712890499507, 254712890542110⟩ = true)

theorem expBase73 : Contains FixedConstants.scale ⟨267672636781412, 267672636804041⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (73 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨254547105106133, 254547105149172⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (73 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log73 (by decide :
    checkBase ⟨1207656970539682, 1207656972003362⟩ ⟨267672636781412, 267672636804041⟩ ⟨254547105106133, 254547105149172⟩ = true)

theorem expBase74 : Contains FixedConstants.scale ⟨267629962121367, 267629962156659⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (74 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨254465947424919, 254465947492033⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (74 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log74 (by decide :
    checkBase ⟨1211486620572266, 1211486623161848⟩ ⟨267629962121367, 267629962156659⟩ ⟨254465947424919, 254465947492033⟩ = true)

theorem expBase76 : Contains FixedConstants.scale ⟨267546335863108, 267546335911176⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (76 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨254306946465643, 254306946557023⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (76 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log76 (by decide :
    checkBase ⟨1218993064235682, 1218993067951162⟩ ⟨267546335863108, 267546335911176⟩ ⟨254306946465643, 254306946557023⟩ = true)

theorem expBase77 : Contains FixedConstants.scale ⟨267505353997790, 267505354034062⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (77 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨254229044633841, 254229044702786⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (77 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log77 (by decide :
    checkBase ⟨1222672528638033, 1222672531283913⟩ ⟨267505353997790, 267505354034062⟩ ⟨254229044633841, 254229044702786⟩ = true)

theorem expBase79 : Contains FixedConstants.scale ⟨267424981461848, 267424981485193⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (79 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨254076300300702, 254076300345062⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (79 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log79 (by decide :
    checkBase ⟨1229890231775998, 1229890233239678⟩ ⟨267424981461848, 267424981485193⟩ ⟨254076300300702, 254076300345062⟩ = true)

theorem expBase80 : Contains FixedConstants.scale ⟨267385563866192, 267385563939791⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (80 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨254001405736095, 254001405875926⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (80 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log80 (by decide :
    checkBase ⟨1233430841952914, 1233430847920194⟩ ⟨267385563866192, 267385563939791⟩ ⟨254001405736095, 254001405875926⟩ = true)

theorem expBase82 : Contains FixedConstants.scale ⟨267308202639010, 267308202675245⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (82 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨253854449276850, 253854449345674⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (82 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log82 (by decide :
    checkBase ⟨1240381196195512, 1240381198785092⟩ ⟨267308202639010, 267308202675245⟩ ⟨253854449276850, 253854449345674⟩ = true)

theorem expBase83 : Contains FixedConstants.scale ⟨267270234961768, 267270234985595⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (83 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨253782340907515, 253782340952765⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (83 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log83 (by decide :
    checkBase ⟨1243793056431950, 1243793057895630⟩ ⟨267270234961768, 267270234985595⟩ ⟨253782340907515, 253782340952765⟩ = true)

theorem expBase85 : Contains FixedConstants.scale ⟨267195668667439, 267195668704034⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (85 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨253640754105219, 253640754174697⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (85 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log85 (by decide :
    checkBase ⟨1250495157655634, 1250495160245218⟩ ⟨267195668667439, 267195668704034⟩ ⟨253640754105219, 253640754174697⟩ = true)

theorem expBase86 : Contains FixedConstants.scale ⟨267159048545535, 267159048582875⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (86 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨253571234124747, 253571234195629⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (86 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log86 (by decide :
    checkBase ⟨1253787300175553, 1253787302821429⟩ ⟨267159048545535, 267159048582875⟩ ⟨253571234124747, 253571234195629⟩ = true)

theorem expBase88 : Contains FixedConstants.scale ⟨267087083331114, 267087083393733⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (88 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨253434642453674, 253434642572511⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (88 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log88 (by decide :
    checkBase ⟨1260258273141265, 1260258278038941⟩ ⟨267087083331114, 267087083393733⟩ ⟨253434642453674, 253434642572511⟩ = true)

theorem expBase89 : Contains FixedConstants.scale ⟨267051718910947, 267051718936129⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (89 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨253367533436557, 253367533484342⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (89 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log89 (by decide :
    checkBase ⟨1263438816877705, 1263438818397681⟩ ⟨267051718910947, 267051718936129⟩ ⟨253367533436557, 253367533484342⟩ = true)

theorem expBase91 : Contains FixedConstants.scale ⟨266982180379201, 266982180417143⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (91 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨253235600098492, 253235600170470⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (91 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log91 (by decide :
    checkBase ⟨1269694073214579, 1269694075860459⟩ ⟨266982180379201, 266982180417143⟩ ⟨253235600098492, 253235600170470⟩ = true)

theorem expBase92 : Contains FixedConstants.scale ⟨266947988807534, 266947988858110⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (92 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨253170742071472, 253170742167405⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (92 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log92 (by decide :
    checkBase ⟨1272770332527819, 1272770336299595⟩ ⟨266947988807534, 266947988858110⟩ ⟨253170742071472, 253170742167405⟩ = true)

theorem expBase94 : Contains FixedConstants.scale ⟨266880719498949, 266880719537255⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (94 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨253043163099692, 253043163172333⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (94 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log94 (by decide :
    checkBase ⟨1278823791702925, 1278823794348803⟩ ⟨266880719498949, 266880719537255⟩ ⟨253043163099692, 253043163172333⟩ = true)

theorem expBase95 : Contains FixedConstants.scale ⟨266847625914982, 266847625952784⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (95 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨252980411575486, 252980411647162⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (95 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log95 (by decide :
    checkBase ⟨1281802390707914, 1281802393297498⟩ ⟨266847625914982, 266847625952784⟩ ⟨252980411575486, 252980411647162⟩ = true)

theorem expBase97 : Contains FixedConstants.scale ⟨266782483170609, 266782483196774⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (97 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨252856911681491, 252856911731091⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (97 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log97 (by decide :
    checkBase ⟨1287666665368161, 1287666666888137⟩ ⟨266782483170609, 266782483196774⟩ ⟨252856911681491, 252856911731091⟩ = true)

theorem expBase98 : Contains FixedConstants.scale ⟨266750419601538, 266750419652834⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (98 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨252796135518439, 252796135615665⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (98 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log98 (by decide :
    checkBase ⟨1290553612387665, 1290553616159445⟩ ⟨266750419601538, 266750419652834⟩ ⟨252796135518439, 252796135615665⟩ = true)

theorem expBase100 : Contains FixedConstants.scale ⟨266687273781623, 266687273845036⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (100 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨252676464630050, 252676464750214⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (100 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log100 (by decide :
    checkBase ⟨1296240168425146, 1296240173266530⟩ ⟨266687273781623, 266687273845036⟩ ⟨252676464630050, 252676464750214⟩ = true)

theorem expBase101 : Contains FixedConstants.scale ⟨266656178426102, 266656178452762⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (101 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨252617544634905, 252617544685419⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (101 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log101 (by decide :
    checkBase ⟨1299040939230455, 1299040940750431⟩ ⟨266656178426102, 266656178452762⟩ ⟨252617544634905, 252617544685419⟩ = true)

theorem expBase103 : Contains FixedConstants.scale ⟨266594911402266, 266594911429175⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (103 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨252501474966429, 252501475017403⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (103 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log103 (by decide :
    checkBase ⟨1304560233257805, 1304560234777783⟩ ⟨266594911402266, 266594911429175⟩ ⟨252501474966429, 252501475017403⟩ = true)

theorem expBase104 : Contains FixedConstants.scale ⟨266564727745136, 266564727809654⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (104 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨252444302183500, 252444302305701⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (104 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log104 (by decide :
    checkBase ⟨1307279817717811, 1307279822615487⟩ ⟨266564727745136, 266564727809654⟩ ⟨252444302183500, 252444302305701⟩ = true)

theorem expBase106 : Contains FixedConstants.scale ⟨266505231543654, 266505231583429⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (106 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨252331625603604, 252331625678925⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (106 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log106 (by decide :
    checkBase ⟨1312641409079463, 1312641411725339⟩ ⟨266505231543654, 266505231583429⟩ ⟨252331625603604, 252331625678925⟩ = true)

theorem expBase107 : Contains FixedConstants.scale ⟨266475907988212, 266475908015618⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (107 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨252276100589703, 252276100641596⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (107 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log107 (by decide :
    checkBase ⟨1315284386588703, 1315284388108679⟩ ⟨266475907988212, 266475908015618⟩ ⟨252276100589703, 252276100641596⟩ = true)

theorem expBase109 : Contains FixedConstants.scale ⟨266418083636903, 266418083664558⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (109 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨252166626384421, 252166626436774⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (109 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log109 (by decide :
    checkBase ⟨1320497035127689, 1320497036647665⟩ ⟨266418083636903, 266418083664558⟩ ⟨252166626384421, 252166626436774⟩ = true)

theorem expBase110 : Contains FixedConstants.scale ⟨266389572742344, 266389572795099⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (110 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨252112657740072, 252112657839929⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (110 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log110 (by decide :
    checkBase ⟨1323067599613497, 1323067603385277⟩ ⟨266389572742344, 266389572795099⟩ ⟨252112657740072, 252112657839929⟩ = true)

theorem expBase112 : Contains FixedConstants.scale ⟨266333329347877, 266333329425844⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (112 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨252006210820087, 252006210967633⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (112 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log112 (by decide :
    checkBase ⟨1328139356890897, 1328139362914473⟩ ⟨266333329347877, 266333329425844⟩ ⟨252006210820087, 252006210967633⟩ = true)

theorem expBase113 : Contains FixedConstants.scale ⟨266305587579823, 266305587607978⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (113 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨251953714696052, 251953714749329⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (113 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log113 (by decide :
    checkBase ⟨1330641375409949, 1330641376929925⟩ ⟨266305587579823, 266305587607978⟩ ⟨251953714696052, 251953714749329⟩ = true)

theorem expBase115 : Contains FixedConstants.scale ⟨266250841470574, 266250841511461⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (115 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨251850133934499, 251850134011851⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (115 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log115 (by decide :
    checkBase ⟨1335579659000051, 1335579661645931⟩ ⟨266250841470574, 266250841511461⟩ ⟨251850133934499, 251850134011851⟩ = true)

theorem expBase116 : Contains FixedConstants.scale ⟨266223828578894, 266223828632384⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (116 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨251799032835735, 251799032936919⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (116 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log116 (by decide :
    checkBase ⟨1338016686443421, 1338016690215197⟩ ⟨266223828578894, 266223828632384⟩ ⟨251799032835735, 251799032936919⟩ = true)

theorem expBase118 : Contains FixedConstants.scale ⟨266170502533803, 266170502575062⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (118 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨251698169574500, 251698169652532⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (118 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log118 (by decide :
    checkBase ⟨1342828342238063, 1342828344883939⟩ ⟨266170502533803, 266170502575062⟩ ⟨251698169574500, 251698169652532⟩ = true)

theorem expBase119 : Contains FixedConstants.scale ⟨266144181437821, 266144181479204⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (119 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨251648392126951, 251648392205210⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (119 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log119 (by decide :
    checkBase ⟨1345203672593617, 1345203675239497⟩ ⟨266144181437821, 266144181479204⟩ ⟨251648392126951, 251648392205210⟩ = true)

theorem expBase121 : Contains FixedConstants.scale ⟨266092204024407, 266092204066663⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (121 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨251550108894230, 251550108974125⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (121 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log121 (by decide :
    checkBase ⟨1349895030801848, 1349895033504024⟩ ⟨266092204024407, 266092204066663⟩ ⟨251550108894230, 251550108974125⟩ = true)

theorem expBase122 : Contains FixedConstants.scale ⟨266066540360335, 266066540402092⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (122 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨251501588974597, 251501589053540⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (122 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log122 (by decide :
    checkBase ⟨1352211710356499, 1352211713002375⟩ ⟨266066540360335, 266066540402092⟩ ⟨251501588974597, 251501589053540⟩ = true)

theorem expBase124 : Contains FixedConstants.scale ⟨266015845412166, 266015845466642⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (124 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨251405758470288, 251405758573258⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (124 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log124 (by decide :
    checkBase ⟨1356788639527235, 1356788643299011⟩ ⟨266015845412166, 266015845466642⟩ ⟨251405758470288, 251405758573258⟩ = true)

theorem expBase125 : Contains FixedConstants.scale ⟨265990807314049, 265990807368025⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (125 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨251358434779474, 251358434881489⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (125 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log125 (by decide :
    checkBase ⟨1359049494897378, 1359049498612866⟩ ⟨265990807314049, 265990807368025⟩ ⟨251358434779474, 251358434881489⟩ = true)

theorem expBase127 : Contains FixedConstants.scale ⟨265941333431973, 265941333461887⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (127 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨251264938908860, 251264938965387⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (127 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log127 (by decide :
    checkBase ⟨1363517446578647, 1363517448098623⟩ ⟨265941333431973, 265941333461887⟩ ⟨251264938908860, 251264938965387⟩ = true)

theorem expBase128 : Contains FixedConstants.scale ⟨265916891255167, 265916891359997⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (128 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨251218754438341, 251218754636414⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (128 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log128 (by decide :
    checkBase ⟨1365725101394129, 1365725109669501⟩ ⟨265916891255167, 265916891359997⟩ ⟨251218754438341, 251218754636414⟩ = true)

theorem expBase130 : Contains FixedConstants.scale ⟨265868581312216, 265868581367433⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (130 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨251127483355767, 251127483460079⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (130 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log130 (by decide :
    checkBase ⟨1370089144190043, 1370089147961823⟩ ⟨265868581312216, 265868581367433⟩ ⟨251127483355767, 251127483460079⟩ = true)

theorem expBase131 : Contains FixedConstants.scale ⟨265844707586656, 265844707617075⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (131 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨251082385289559, 251082385347019⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (131 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log131 (by decide :
    checkBase ⟨1372246052243551, 1372246053763527⟩ ⟨265844707586656, 265844707617075⟩ ⟨251082385289559, 251082385347019⟩ = true)

theorem expBase133 : Contains FixedConstants.scale ⟨265797508327191, 265797508370322⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (133 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250993236622829, 250993236704288⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (133 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log133 (by decide :
    checkBase ⟨1376510905645897, 1376510908291777⟩ ⟨265797508327191, 265797508370322⟩ ⟨250993236622829, 250993236704288⟩ = true)

theorem expBase134 : Contains FixedConstants.scale ⟨265774177297796, 265774177341052⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (134 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250949175460563, 250949175542250⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (134 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log134 (by decide :
    checkBase ⟨1378619342296411, 1378619344942287⟩ ⟨265774177297796, 265774177341052⟩ ⟨250949175460563, 250949175542250⟩ = true)

theorem expBase136 : Contains FixedConstants.scale ⟨265728039096151, 265728039164570⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (136 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250862053838878, 250862053968061⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (136 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log136 (by decide :
    checkBase ⟨1382789417096849, 1382789421994525⟩ ⟨265728039096151, 265728039164570⟩ ⟨250862053838878, 250862053968061⟩ = true)

theorem expBase137 : Contains FixedConstants.scale ⟨265705226801758, 265705226832935⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (137 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250818983537377, 250818983596238⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (137 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log137 (by decide :
    checkBase ⟨1384851515749997, 1384851517269973⟩ ⟨265705226801758, 265705226832935⟩ ⟨250818983537377, 250818983596238⟩ = true)

theorem expBase139 : Contains FixedConstants.scale ⟨265660103276557, 265660103307987⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (139 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250733799848429, 250733799907758⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (139 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log139 (by decide :
    checkBase ⟨1388930934642955, 1388930936162931⟩ ⟨265660103276557, 265660103307987⟩ ⟨250733799848429, 250733799907758⟩ = true)

theorem expBase140 : Contains FixedConstants.scale ⟨265637787222580, 265637787291492⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (140 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250691677196743, 250691677326813⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (140 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log140 (by decide :
    checkBase ⟨1390948683363129, 1390948688260809⟩ ⟨265637787222580, 265637787291492⟩ ⟨250691677196743, 250691677326813⟩ = true)

theorem expBase142 : Contains FixedConstants.scale ⟨265593634946871, 265593634991129⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (142 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250608348026630, 250608348110153⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (142 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log142 (by decide :
    checkBase ⟨1394941304293059, 1394941306938935⟩ ⟨265593634946871, 265593634991129⟩ ⟨250608348026630, 250608348110153⟩ = true)

theorem expBase143 : Contains FixedConstants.scale ⟨265571794172908, 265571794217915⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (143 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250567132767604, 250567132852534⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (143 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log143 (by decide :
    checkBase ⟨1396916575378394, 1396916578080570⟩ ⟨265571794172908, 265571794217915⟩ ⟨250567132767604, 250567132852534⟩ = true)

theorem expBase145 : Contains FixedConstants.scale ⟨265528572419918, 265528572464554⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (145 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250485579909421, 250485579993637⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (145 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log145 (by decide :
    checkBase ⟨1400826012915653, 1400826015561533⟩ ⟨265528572419918, 265528572464554⟩ ⟨250485579909421, 250485579993637⟩ = true)

theorem expBase146 : Contains FixedConstants.scale ⟨265507187197106, 265507187241867⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (146 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250445234162978, 250445234247422⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (146 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log146 (by decide :
    checkBase ⟨1402760556453129, 1402760559099005⟩ ⟨265507187197106, 265507187241867⟩ ⟨250445234162978, 250445234247422⟩ = true)

theorem expBase148 : Contains FixedConstants.scale ⟨265464857771411, 265464857828866⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (148 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250365384287915, 250365384396290⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (148 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log148 (by decide :
    checkBase ⟨1406590206485713, 1406590210257491⟩ ⟨265464857771411, 265464857828866⟩ ⟨250365384287915, 250365384396290⟩ = true)

theorem expBase149 : Contains FixedConstants.scale ⟨265443909599802, 265443909632497⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (149 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨250325872541267, 250325872602934⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (149 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log149 (by decide :
    checkBase ⟨1408485669163025, 1408485670683001⟩ ⟨265443909599802, 265443909632497⟩ ⟨250325872541267, 250325872602934⟩ = true)

end F8Direct.FixedExpBase
