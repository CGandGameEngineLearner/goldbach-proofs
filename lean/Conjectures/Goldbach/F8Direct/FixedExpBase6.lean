import Conjectures.Goldbach.F8Direct.FixedExpKernel
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs18
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs19
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs20
import Conjectures.Goldbach.F8Direct.FixedIntegerLogs21

namespace F8Direct.FixedExpBase
open FixedPoint FixedExp

theorem expBase901 : Contains FixedConstants.scale ⟨259904686461188, 259904686592062⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (901 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239987393671329, 239987393913019⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (901 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log901 (by decide :
    checkBase ⟨1915016482522524, 1915016485337292⟩ ⟨259904686461188, 259904686592062⟩ ⟨239987393671329, 239987393913019⟩ = true)

theorem expBase902 : Contains FixedConstants.scale ⟨259901307931769, 259901308074923⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (902 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239981154467174, 239981154731539⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (902 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log902 (by decide :
    checkBase ⟨1915328711596436, 1915328715537104⟩ ⟨259901307931769, 259901308074923⟩ ⟨239981154467174, 239981154731539⟩ = true)

theorem expBase904 : Contains FixedConstants.scale ⟨259894562233109, 259894562388641⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (904 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239968697280585, 239968697567801⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (904 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log904 (by decide :
    checkBase ⟨1915952133150290, 1915952138216854⟩ ⟨259894562233109, 259894562388641⟩ ⟨239968697280585, 239968697567801⟩ = true)

theorem expBase905 : Contains FixedConstants.scale ⟨259891195058869, 259891195190133⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (905 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239962479288376, 239962479530774⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (905 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log905 (by decide :
    checkBase ⟨1916263328316952, 1916263331131720⟩ ⟨259891195058869, 259891195190133⟩ ⟨239962479288376, 239962479530774⟩ = true)

theorem expBase907 : Contains FixedConstants.scale ⟨259884471970368, 259884472089646⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (907 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239950064338206, 239950064558464⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (907 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log907 (by decide :
    checkBase ⟨1916884686691750, 1916884688380614⟩ ⟨259884471970368, 259884472089646⟩ ⟨239950064338206, 239950064558464⟩ = true)

theorem expBase908 : Contains FixedConstants.scale ⟨259881116033239, 259881116176978⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (908 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239943867337479, 239943867602904⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (908 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log908 (by decide :
    checkBase ⟨1917194850860828, 1917194854801492⟩ ⟨259881116033239, 259881116176978⟩ ⟨239943867337479, 239943867602904⟩ = true)

theorem expBase910 : Contains FixedConstants.scale ⟨259874415380537, 259874415536654⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (910 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239931494296910, 239931494585184⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (910 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log910 (by decide :
    checkBase ⟨1917814157427152, 1917814162493724⟩ ⟨259874415380537, 259874415536654⟩ ⟨239931494296910, 239931494585184⟩ = true)

theorem expBase911 : Contains FixedConstants.scale ⟨259871070660641, 259871070780310⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (911 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239925318248551, 239925318469521⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (911 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log911 (by decide :
    checkBase ⟨1918123302449356, 1918123304138220⟩ ⟨259871070660641, 259871070780310⟩ ⟨239925318248551, 239925318469521⟩ = true)

theorem expBase913 : Contains FixedConstants.scale ⟨259864392307283, 259864392439329⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (913 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239912986860820, 239912987104637⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (913 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log913 (by decide :
    checkBase ⟨1918740571832874, 1918740574647642⟩ ⟨259864392307283, 259864392439329⟩ ⟨239912986860820, 239912987104637⟩ = true)

theorem expBase914 : Contains FixedConstants.scale ⟨259861058682132, 259861058814275⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (914 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239906831536268, 239906831780261⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (914 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log914 (by decide :
    checkBase ⟨1919048699903650, 1919048702718414⟩ ⟨259861058682132, 259861058814275⟩ ⟨239906831536268, 239906831780261⟩ = true)

theorem expBase916 : Contains FixedConstants.scale ⟨259854402481326, 259854402625846⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (916 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239894541525582, 239894541792422⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (916 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log916 (by decide :
    checkBase ⟨1919663945436386, 1919663949377050⟩ ⟨259854402481326, 259854402625846⟩ ⟨239894541525582, 239894541792422⟩ = true)

theorem expBase917 : Contains FixedConstants.scale ⟨259851079901816, 259851080034252⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (917 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239888406831809, 239888407076334⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (917 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log917 (by decide :
    checkBase ⟨1919971065480660, 1919971068295428⟩ ⟨259851079901816, 259851080034252⟩ ⟨239888406831809, 239888407076334⟩ = true)

theorem expBase919 : Contains FixedConstants.scale ⟨259844445719967, 259844445840417⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (919 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239876157946798, 239876158169187⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (919 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log919 (by decide :
    checkBase ⟨1920584301529552, 1920584303218416⟩ ⟨259844445719967, 259844445840417⟩ ⟨239876157946798, 239876158169187⟩ = true)

theorem expBase920 : Contains FixedConstants.scale ⟨259841134077215, 259841134246483⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (920 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239870043680430, 239870043992948⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (920 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log920 (by decide :
    checkBase ⟨1920890416740392, 1920890422932860⟩ ⟨259841134077215, 259841134246483⟩ ⟨239870043680430, 239870043992948⟩ = true)

theorem expBase922 : Contains FixedConstants.scale ⟨259834521770145, 259834521903068⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (922 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239857835650241, 239857835895649⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (922 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log922 (by decide :
    checkBase ⟨1921501656401226, 1921501659215990⟩ ⟨259834521770145, 259834521903068⟩ ⟨239857835650241, 239857835895649⟩ = true)

theorem expBase923 : Contains FixedConstants.scale ⟨259831221047272, 259831221180292⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (923 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239851741777799, 239851742023383⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (923 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log923 (by decide :
    checkBase ⟨1921806778357082, 1921806781171850⟩ ⟨259831221047272, 259831221180292⟩ ⟨239851741777799, 239851742023383⟩ = true)

theorem expBase925 : Contains FixedConstants.scale ⟨259824630435889, 259824630580673⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (925 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239839574267173, 239839574534469⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (925 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log925 (by decide :
    checkBase ⟨1922416031257071, 1922416035141449⟩ ⟨259824630435889, 259824630580673⟩ ⟨239839574267173, 239839574534469⟩ = true)

theorem expBase926 : Contains FixedConstants.scale ⟨259821340543249, 259821340676560⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (926 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239833500620857, 239833500866969⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (926 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log926 (by decide :
    checkBase ⟨1922720164696846, 1922720167511610⟩ ⟨259821340543249, 259821340676560⟩ ⟨239833500620857, 239833500866969⟩ = true)

theorem expBase928 : Contains FixedConstants.scale ⟨259814771491674, 259814771673895⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (928 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239821373374378, 239821373710776⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (928 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log928 (by decide :
    checkBase ⟨1923327444183762, 1923327451502126⟩ ⟨259814771491674, 259814771673895⟩ ⟨239821373374378, 239821373710776⟩ = true)

theorem expBase929 : Contains FixedConstants.scale ⟨259811492377776, 259811492499200⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (929 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239815319856856, 239815320081014⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (929 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log929 (by decide :
    checkBase ⟨1923630597245060, 1923630598933924⟩ ⟨259811492377776, 259811492499200⟩ ⟨239815319856856, 239815320081014⟩ = true)

theorem expBase931 : Contains FixedConstants.scale ⟨259804944776726, 259804944922700⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (931 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239803232668256, 239803232937729⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (931 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log931 (by decide :
    checkBase ⟨1924235918883006, 1924235922823678⟩ ⟨259804944776726, 259804944922700⟩ ⟨239803232668256, 239803232937729⟩ = true)

theorem expBase932 : Contains FixedConstants.scale ⟨259801676316791, 259801676462864⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (932 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239797199046928, 239797199316580⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (932 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log932 (by decide :
    checkBase ⟨1924538092800074, 1924538096740738⟩ ⟨259801676316791, 259801676462864⟩ ⟨239797199046928, 239797199316580⟩ = true)

theorem expBase934 : Contains FixedConstants.scale ⟨259795150033682, 259795150167770⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (934 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239785151666976, 239785151914498⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (934 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log934 (by decide :
    checkBase ⟨1925141469749938, 1925141472564702⟩ ⟨259795150033682, 259795150167770⟩ ⟨239785151666976, 239785151914498⟩ = true)

theorem expBase935 : Contains FixedConstants.scale ⟨259791892182925, 259791892329288⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (935 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239779137856944, 239779138127121⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (935 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log935 (by decide :
    checkBase ⟨1925442673056558, 1925442676997230⟩ ⟨259791892182925, 259791892329288⟩ ⟨239779137856944, 239779138127121⟩ = true)

theorem expBase937 : Contains FixedConstants.scale ⟨259785387068389, 259785387190590⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (937 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239767130005477, 239767130231047⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (937 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log937 (by decide :
    checkBase ⟨1926044116655798, 1926044118344662⟩ ⟨259785387068389, 259785387190590⟩ ⟨239767130005477, 239767130231047⟩ = true)

theorem expBase938 : Contains FixedConstants.scale ⟨259782139758763, 259782139905417⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (938 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239761135878927, 239761136149631⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (938 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log938 (by decide :
    checkBase ⟨1926344355533520, 1926344359474188⟩ ⟨259782139758763, 259782139905417⟩ ⟨239761135878927, 239761136149631⟩ = true)

theorem expBase940 : Contains FixedConstants.scale ⟨259775655652132, 259775655811155⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (940 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239749167254981, 239749167548509⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (940 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log940 (by decide :
    checkBase ⟨1926943875915498, 1926943880982068⟩ ⟨259775655652132, 259775655811155⟩ ⟨239749167254981, 239749167548509⟩ = true)

theorem expBase941 : Contains FixedConstants.scale ⟨259772418852358, 259772418974947⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (941 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239743192751990, 239743192978265⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (941 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log941 (by decide :
    checkBase ⟨1927243159903324, 1927243161592188⟩ ⟨259772418852358, 259772418974947⟩ ⟨239743192751990, 239743192978265⟩ = true)

theorem expBase943 : Contains FixedConstants.scale ⟨259765955637329, 259765955772289⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (943 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239731263136543, 239731263385646⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (943 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log943 (by decide :
    checkBase ⟨1927840770982990, 1927840773797758⟩ ⟨259765955637329, 259765955772289⟩ ⟨239731263136543, 239731263385646⟩ = true)

theorem expBase944 : Contains FixedConstants.scale ⟨259762729213407, 259762729384992⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (944 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239725308007613, 239725308324313⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (944 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log944 (by decide :
    checkBase ⟨1928139099978404, 1928139106170868⟩ ⟨259762729213407, 259762729384992⟩ ⟨239725308007613, 239725308324313⟩ = true)

theorem expBase946 : Contains FixedConstants.scale ⟨259756286774116, 259756286922151⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (946 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239713417182502, 239713417455729⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (946 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log946 (by decide :
    checkBase ⟨1928734815576477, 1928734819573441⟩ ⟨259756286774116, 259756286922151⟩ ⟨239713417182502, 239713417455729⟩ = true)

theorem expBase947 : Contains FixedConstants.scale ⟨259753070727334, 259753070850505⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (947 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239707481427868, 239707481655201⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (947 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log947 (by decide :
    checkBase ⟨1929032201795054, 1929032203483918⟩ ⟨259753070727334, 259753070850505⟩ ⟨239707481427868, 239707481655201⟩ = true)

theorem expBase949 : Contains FixedConstants.scale ⟨259746648896583, 259746649032123⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (949 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239695629080233, 239695629330388⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (949 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log949 (by decide :
    checkBase ⟨1929626030517152, 1929626033331920⟩ ⟨259746648896583, 259746649032123⟩ ⟨239695629080233, 239695629330388⟩ = true)

theorem expBase950 : Contains FixedConstants.scale ⟨259743443105210, 259743443264588⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (950 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239689712473099, 239689712767246⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (950 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log950 (by decide :
    checkBase ⟨1929922474920487, 1929922479930763⟩ ⟨259743443105210, 259743443264588⟩ ⟨239689712473099, 239689712767246⟩ = true)

theorem expBase952 : Contains FixedConstants.scale ⟨259737041769318, 259737041941673⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (952 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239677898388906, 239677898706996⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (952 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log952 (by decide :
    checkBase ⟨1930514430333958, 1930514436526426⟩ ⟨259737041769318, 259737041941673⟩ ⟨239677898388906, 239677898706996⟩ = true)

theorem expBase953 : Contains FixedConstants.scale ⟨259733846229253, 259733846353003⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (953 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239672000919601, 239672001147985⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (953 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log953 (by decide :
    checkBase ⟨1930809944399480, 1930809946088344⟩ ⟨259733846229253, 259733846353003⟩ ⟨239672000919601, 239672001147985⟩ = true)

theorem expBase955 : Contains FixedConstants.scale ⟨259727465259157, 259727465395276⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (955 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239660224856474, 239660225107679⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (955 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log955 (by decide :
    checkBase ⟨1931400038344006, 1931400041158774⟩ ⟨259727465259157, 259727465395276⟩ ⟨239660224856474, 239660225107679⟩ = true)

theorem expBase956 : Contains FixedConstants.scale ⟨259724279839220, 259724279987610⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (956 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239654346280820, 239654346554668⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (956 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log956 (by decide :
    checkBase ⟨1931694621770456, 1931694625711120⟩ ⟨259724279839220, 259724279987610⟩ ⟨239654346280820, 239654346554668⟩ = true)

theorem expBase958 : Contains FixedConstants.scale ⟨259717919118380, 259717919254788⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (958 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239642608019541, 239642608271270⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (958 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log958 (by decide :
    checkBase ⟨1932282867012940, 1932282869827704⟩ ⟨259717919118380, 259717919254788⟩ ⟨239642608019541, 239642608271270⟩ = true)

theorem expBase959 : Contains FixedConstants.scale ⟨259714743791173, 259714743927677⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (959 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239636748284918, 239636748536821⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (959 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log959 (by decide :
    checkBase ⟨1932576528987106, 1932576531801874⟩ ⟨259714743791173, 259714743927677⟩ ⟨239636748284918, 239636748536821⟩ = true)

theorem expBase961 : Contains FixedConstants.scale ⟨259708403174100, 259708403310797⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (961 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239625047552894, 239625047805148⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (961 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log961 (by decide :
    checkBase ⟨1933162935400682, 1933162938215450⟩ ⟨259708403174100, 259708403310797⟩ ⟨239625047552894, 239625047805148⟩ = true)

theorem expBase962 : Contains FixedConstants.scale ⟨259705237864145, 259705238013110⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (962 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239619206517972, 239619206792860⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (962 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log962 (by decide :
    checkBase ⟨1933455680549736, 1933455684490406⟩ ⟨259705237864145, 259705238013110⟩ ⟨239619206517972, 239619206792860⟩ = true)

theorem expBase964 : Contains FixedConstants.scale ⟨259698917230898, 259698917380056⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (964 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239607543089806, 239607543365044⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (964 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log964 (by decide :
    checkBase ⟨1934040260150736, 1934040264091402⟩ ⟨259698917230898, 259698917380056⟩ ⟨239607543089806, 239607543365044⟩ = true)

theorem expBase965 : Contains FixedConstants.scale ⟨259695761893732, 259695762030813⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (965 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239601720670513, 239601720923463⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (965 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log965 (by decide :
    checkBase ⟨1934332095863770, 1934332098678540⟩ ⟨259695761893732, 259695762030813⟩ ⟨239601720670513, 239601720923463⟩ = true)

theorem expBase967 : Contains FixedConstants.scale ⟨259689461125555, 259689461250655⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (967 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239590094323038, 239590094553874⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (967 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log967 (by decide :
    checkBase ⟨1934914860561486, 1934914862250350⟩ ⟨259689461125555, 259689461250655⟩ ⟨239590094323038, 239590094553874⟩ = true)

theorem expBase968 : Contains FixedConstants.scale ⟨259686315655860, 259686315830356⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (968 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239584290323033, 239584290645011⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (968 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log968 (by decide :
    checkBase ⟨1935205788542189, 1935205794790953⟩ ⟨259686315655860, 259686315830356⟩ ⟨239584290323033, 239584290645011⟩ = true)

theorem expBase970 : Contains FixedConstants.scale ⟨259680034629645, 259680034779378⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (970 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239572700825098, 239572701101377⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (970 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log970 (by decide :
    checkBase ⟨1935786749580734, 1935786753521402⟩ ⟨259680034629645, 259680034779378⟩ ⟨239572700825098, 239572701101377⟩ = true)

theorem expBase971 : Contains FixedConstants.scale ⟨259676899033994, 259676899159478⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (971 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239566915254524, 239566915486058⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (971 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log971 (by decide :
    checkBase ⟨1936076781619934, 1936076783308798⟩ ⟨259676899033994, 259676899159478⟩ ⟨239566915254524, 239566915486058⟩ = true)

theorem expBase973 : Contains FixedConstants.scale ⟨259670637601694, 259670637739543⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (973 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239555362329008, 239555362583350⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (973 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log973 (by decide :
    checkBase ⟨1936655947880064, 1936655950694832⟩ ⟨259670637601694, 259670637739543⟩ ⟨239555362329008, 239555362583350⟩ = true)

theorem expBase974 : Contains FixedConstants.scale ⟨259667511769819, 259667511907765⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (974 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239549594982438, 239549595236957⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (974 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log974 (by decide :
    checkBase ⟨1936945085015620, 1936945087830384⟩ ⟨259667511769819, 259667511907765⟩ ⟨239549594982438, 239549595236957⟩ = true)

theorem expBase976 : Contains FixedConstants.scale ⟨259661269816710, 259661269991362⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (976 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239538078413752, 239538078735987⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (976 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log976 (by decide :
    checkBase ⟨1937522468096840, 1937522474289304⟩ ⟨259661269816710, 259661269991362⟩ ⟨239538078413752, 239538078735987⟩ = true)

theorem expBase977 : Contains FixedConstants.scale ⟨259658153724712, 259658153850773⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (977 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239532329245144, 239532329477725⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (977 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log977 (by decide :
    checkBase ⟨1937810719197906, 1937810720886770⟩ ⟨259658153724712, 259658153850773⟩ ⟨239532329245144, 239532329477725⟩ = true)

theorem expBase979 : Contains FixedConstants.scale ⟨259651931154316, 259651931293349⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (979 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239520848851404, 239520849107912⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (979 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log979 (by decide :
    checkBase ⟨1938386332278629, 1938386335149693⟩ ⟨259651931154316, 259651931293349⟩ ⟨239520848851404, 239520849107912⟩ = true)

theorem expBase980 : Contains FixedConstants.scale ⟨259648824675932, 259648824850965⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (980 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239515117625873, 239515117948796⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (980 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log980 (by decide :
    checkBase ⟨1938673696600238, 1938673702792710⟩ ⟨259648824675932, 259648824850965⟩ ⟨239515117625873, 239515117948796⟩ = true)

theorem expBase982 : Contains FixedConstants.scale ⟨259642621382334, 259642621521046⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (982 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239503673207828, 239503673463735⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (982 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log982 (by decide :
    checkBase ⟨1939247551651404, 1939247554466168⟩ ⟨259642621382334, 259642621521046⟩ ⟨239503673207828, 239503673463735⟩ = true)

theorem expBase983 : Contains FixedConstants.scale ⟨259639524524113, 259639524650750⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (983 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239497959935546, 239497960169173⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (983 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log983 (by decide :
    checkBase ⟨1939534040765002, 1939534042453866⟩ ⟨259639524524113, 259639524650750⟩ ⟨239497959935546, 239497960169173⟩ = true)

theorem expBase985 : Contains FixedConstants.scale ⟨259633340340010, 259633340479008⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (985 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239486551180730, 239486551437155⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (985 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log985 (by decide :
    checkBase ⟨1940106144010322, 1940106146825090⟩ ⟨259633340340010, 259633340479008⟩ ⟨239486551180730, 239486551437155⟩ = true)

theorem expBase986 : Contains FixedConstants.scale ⟨259630253007216, 259630253158480⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (986 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239480855685027, 239480855964077⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (986 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log986 (by decide :
    checkBase ⟨1940391759886482, 1940391763827150⟩ ⟨259630253007216, 259630253158480⟩ ⟨239480855685027, 239480855964077⟩ = true)

theorem expBase988 : Contains FixedConstants.scale ⟨259624087839958, 259624088003583⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (988 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239469482418749, 239469482720595⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (988 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log988 (by decide :
    checkBase ⟨1940962124213152, 1940962129279720⟩ ⟨259624087839958, 259624088003583⟩ ⟨239469482418749, 239469482720595⟩ = true)

theorem expBase989 : Contains FixedConstants.scale ⟨259621010004147, 259621010144135⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (989 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239463804645273, 239463804903512⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (989 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log989 (by decide :
    checkBase ⟨1941246874963031, 1941246877834095⟩ ⟨259621010004147, 259621010144135⟩ ⟨239463804645273, 239463804903512⟩ = true)

theorem expBase991 : Contains FixedConstants.scale ⟨259614863750611, 259614863878013⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (991 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239452466673556, 239452466908572⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (991 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log991 (by decide :
    checkBase ⟨1941815512033340, 1941815513722204⟩ ⟨259614863750611, 259614863878013⟩ ⟨239452466673556, 239452466908572⟩ = true)

theorem expBase992 : Contains FixedConstants.scale ⟨259611795294512, 259611795482855⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (992 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239446806404116, 239446806751544⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (992 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log992 (by decide :
    checkBase ⟨1942099397267576, 1942099404585940⟩ ⟨259611795294512, 259611795482855⟩ ⟨239446806404116, 239446806751544⟩ = true)

theorem expBase994 : Contains FixedConstants.scale ⟨259605667838553, 259605667990580⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (994 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239435503509004, 239435503789435⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (994 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log994 (by decide :
    checkBase ⟨1942666317530168, 1942666321470836⟩ ⟨259605667838553, 259605667990580⟩ ⟨239435503509004, 239435503789435⟩ = true)

theorem expBase995 : Contains FixedConstants.scale ⟨259602608783453, 259602608923406⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (995 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239429860781024, 239429861039181⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (995 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log995 (by decide :
    checkBase ⟨1942949349767820, 1942949352582590⟩ ⟨259602608783453, 259602608923406⟩ ⟨239429860781024, 239429861039181⟩ = true)

theorem expBase997 : Contains FixedConstants.scale ⟨259596499987540, 259596500115514⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (997 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239418592705152, 239418592941207⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (997 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log997 (by decide :
    checkBase ⟨1943514561317236, 1943514563006100⟩ ⟨259596499987540, 259596500115514⟩ ⟨239418592705152, 239418592941207⟩ = true)

theorem expBase998 : Contains FixedConstants.scale ⟨259593450228108, 259593450368345⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (998 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239412967322512, 239412967581183⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (998 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log998 (by decide :
    checkBase ⟨1943796741205700, 1943796744020464⟩ ⟨259593450228108, 259593450368345⟩ ⟨239412967322512, 239412967581183⟩ = true)

theorem expBase1000 : Contains FixedConstants.scale ⟨259587359961484, 259587360149977⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1000 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239401733821058, 239401734168730⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1000 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1000 (by decide :
    checkBase ⟨1944360252637719, 1944360259899795⟩ ⟨259587359961484, 259587360149977⟩ ⟨239401733821058, 239401734168730⟩ = true)

theorem expBase1001 : Contains FixedConstants.scale ⟨259584319477338, 259584319630639⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1001 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239396125744351, 239396126027109⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1001 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1001 (by decide :
    checkBase ⟨1944641588615503, 1944641592612471⟩ ⟨259584319477338, 259584319630639⟩ ⟨239396125744351, 239396126027109⟩ = true)

theorem expBase1003 : Contains FixedConstants.scale ⟨259578247688910, 259578247829624⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1003 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239384926719470, 239384926979006⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1003 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1003 (by decide :
    checkBase ⟨1945203415681124, 1945203418495892⟩ ⟨259578247688910, 259578247829624⟩ ⟨239384926719470, 239384926979006⟩ = true)

theorem expBase1004 : Contains FixedConstants.scale ⟨259575216377219, 259575216530197⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1004 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239379335757235, 239379336039387⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1004 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1004 (by decide :
    checkBase ⟨1945483908391722, 1945483912332386⟩ ⟨259575216377219, 259575216530197⟩ ⟨239379335757235, 239379336039387⟩ = true)

theorem expBase1006 : Contains FixedConstants.scale ⟨259569162925200, 259569163066199⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1006 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239368170943837, 239368171203890⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1006 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1006 (by decide :
    checkBase ⟨1946044058346920, 1946044061161684⟩ ⟨259569162925200, 259569163066199⟩ ⟨239368170943837, 239368171203890⟩ = true)

theorem expBase1007 : Contains FixedConstants.scale ⟨259566140760504, 259566140901598⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1007 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239362597047338, 239362597307563⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1007 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1007 (by decide :
    checkBase ⟨1946323715574804, 1946323718389572⟩ ⟨259566140760504, 259566140901598⟩ ⟨239362597047338, 239362597307563⟩ = true)

theorem expBase1009 : Contains FixedConstants.scale ⟨259560105535550, 259560105664667⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1009 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239351466240214, 239351466478344⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1009 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1009 (by decide :
    checkBase ⟨1946882198417620, 1946882200106484⟩ ⟨259560105535550, 259560105664667⟩ ⟨239351466240214, 239351466478344⟩ = true)

theorem expBase1010 : Contains FixedConstants.scale ⟨259557092444951, 259557092598497⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1010 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239345909273242, 239345909556423⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1010 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1010 (by decide :
    checkBase ⟨1947161023443028, 1947161027383696⟩ ⟨259557092444951, 259557092598497⟩ ⟨239345909273242, 239345909556423⟩ = true)

theorem expBase1012 : Contains FixedConstants.scale ⟨259551075325619, 259551075492130⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1012 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239334812244909, 239334812551993⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1012 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1012 (by decide :
    checkBase ⟨1947717847928743, 1947717853051607⟩ ⟨259551075325619, 259551075492130⟩ ⟨239334812244909, 239334812551993⟩ = true)

theorem expBase1013 : Contains FixedConstants.scale ⟨259548071298013, 259548071427511⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1013 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239329272185239, 239329272424060⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1013 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1013 (by decide :
    checkBase ⟨1947995849629842, 1947995851318706⟩ ⟨259548071298013, 259548071427511⟩ ⟨239329272185239, 239329272424060⟩ = true)

theorem expBase1015 : Contains FixedConstants.scale ⟨259542072183497, 259542072337517⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1015 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239318208746310, 239318209030348⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1015 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1015 (by decide :
    checkBase ⟨1948551026152762, 1948551030093434⟩ ⟨259542072183497, 259542072337517⟩ ⟨239318208746310, 239318209030348⟩ = true)

theorem expBase1016 : Contains FixedConstants.scale ⟨259539077109515, 259539077275794⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1016 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239312685390511, 239312685697153⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1016 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1016 (by decide :
    checkBase ⟨1948828204318988, 1948828209385552⟩ ⟨259539077109515, 259539077275794⟩ ⟨239312685390511, 239312685697153⟩ = true)

theorem expBase1018 : Contains FixedConstants.scale ⟨259533095922879, 259533096065016⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1018 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239301655395658, 239301655657773⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1018 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1018 (by decide :
    checkBase ⟨1949381745400494, 1949381748215258⟩ ⟨259533095922879, 259533096065016⟩ ⟨239301655395658, 239301655657773⟩ = true)

theorem expBase1019 : Contains FixedConstants.scale ⟨259530109786289, 259530109916356⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1019 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239296148712082, 239296148951936⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1019 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1019 (by decide :
    checkBase ⟨1949658108260274, 1949658109949138⟩ ⟨259530109786289, 259530109916356⟩ ⟨239296148712082, 239296148951936⟩ = true)

theorem expBase1021 : Contains FixedConstants.scale ⟨259524146385105, 259524146515362⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1021 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239285151895236, 239285152135435⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1021 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1021 (by decide :
    checkBase ⟨1950210020156142, 1950210021845006⟩ ⟨259524146385105, 259524146515362⟩ ⟨239285151895236, 239285152135435⟩ = true)

theorem expBase1022 : Contains FixedConstants.scale ⟨259521169102763, 259521169257445⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1022 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239279661728861, 239279662014097⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1022 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1022 (by decide :
    checkBase ⟨1950485569690238, 1950485573630906⟩ ⟨259521169102763, 259521169257445⟩ ⟨239279661728861, 239279662014097⟩ = true)

theorem expBase1024 : Contains FixedConstants.scale ⟨259515223351628, 259515223591652⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1024 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239268697836953, 239268698279550⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1024 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1024 (by decide :
    checkBase ⟨1951035859134470, 1951035870956430⟩ ⟨259515223351628, 259515223591652⟩ ⟨239268697836953, 239268698279550⟩ = true)

theorem expBase1025 : Contains FixedConstants.scale ⟨259512254944558, 259512255098914⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1025 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239263224224861, 239263224509486⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1025 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1025 (by decide :
    checkBase ⟨1951310606880317, 1951310610764693⟩ ⟨259512254944558, 259512255098914⟩ ⟨239263224224861, 239263224509486⟩ = true)

theorem expBase1027 : Contains FixedConstants.scale ⟨259506326830336, 259506326973326⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1027 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239252293230312, 239252293493972⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1027 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1027 (by decide :
    checkBase ⟨1951859291753468, 1951859294568236⟩ ⟨259506326830336, 259506326973326⟩ ⟨239252293230312, 239252293493972⟩ = true)

theorem expBase1028 : Contains FixedConstants.scale ⟨259503367142733, 259503367297980⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1028 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239246835883534, 239246836169792⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1028 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1028 (by decide :
    checkBase ⟨1952133232795318, 1952133236735982⟩ ⟨259503367142733, 259503367297980⟩ ⟨239246835883534, 239246836169792⟩ = true)

theorem expBase1030 : Contains FixedConstants.scale ⟨259497456508125, 259497456663562⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1030 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239235937492971, 239235937779573⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1030 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1030 (by decide :
    checkBase ⟨1952680317470378, 1952680321411048⟩ ⟨259497456508125, 259497456663562⟩ ⟨239235937492971, 239235937779573⟩ = true)

theorem expBase1031 : Contains FixedConstants.scale ⟨259494505555839, 259494505687044⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1031 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239230496439082, 239230496681001⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1031 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1031 (by decide :
    checkBase ⟨1952953462699922, 1952953464388786⟩ ⟨259494505555839, 259494505687044⟩ ⟨239230496439082, 239230496681001⟩ = true)

theorem expBase1033 : Contains FixedConstants.scale ⟨259488612304376, 259488612435768⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1033 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239219630471335, 239219630713593⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1033 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1033 (by decide :
    checkBase ⟨1953498957011566, 1953498958700430⟩ ⟨259488612304376, 259488612435768⟩ ⟨239219630471335, 239219630713593⟩ = true)

theorem expBase1034 : Contains FixedConstants.scale ⟨259485669993479, 259485670149901⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1034 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239214205535506, 239214205823911⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1034 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1034 (by decide :
    checkBase ⟨1953771307103849, 1953771311100815⟩ ⟨259485669993479, 259485670149901⟩ ⟨239214205535506, 239214205823911⟩ = true)

theorem expBase1036 : Contains FixedConstants.scale ⟨259479794018172, 259479794186337⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1036 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239203371790043, 239203372100093⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1036 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1036 (by decide :
    checkBase ⟨1954315219722822, 1954315224789392⟩ ⟨259479794018172, 259479794186337⟩ ⟨239203371790043, 239203372100093⟩ = true)

theorem expBase1037 : Contains FixedConstants.scale ⟨259476860347768, 259476860491701⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1037 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239197962968998, 239197963234367⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1037 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1037 (by decide :
    checkBase ⟨1954586783799560, 1954586786614328⟩ ⟨259476860347768, 259476860491701⟩ ⟨239197962968998, 239197963234367⟩ = true)

theorem expBase1039 : Contains FixedConstants.scale ⟨259471001565474, 259471001697432⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1039 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239187161289287, 239187161532573⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1039 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1039 (by decide :
    checkBase ⟨1955129125525890, 1955129127214754⟩ ⟨259471001565474, 259471001697432⟩ ⟨239187161289287, 239187161532573⟩ = true)

theorem expBase1040 : Contains FixedConstants.scale ⟨259468076418191, 259468076611057⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1040 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239181768365015, 239181768720590⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1040 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1040 (by decide :
    checkBase ⟨1955399901930384, 1955399909248752⟩ ⟨259468076418191, 259468076611057⟩ ⟨239181768365015, 239181768720590⟩ = true)

theorem expBase1042 : Contains FixedConstants.scale ⟨259462234735838, 259462234880243⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1042 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239170998576252, 239170998842477⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1042 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1042 (by decide :
    checkBase ⟨1955940682401774, 1955940685216538⟩ ⟨259462234735838, 259462234880243⟩ ⟨239170998576252, 239170998842477⟩ = true)

theorem expBase1043 : Contains FixedConstants.scale ⟨259459318135065, 259459318279564⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1043 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239165621590277, 239165621856672⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1043 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1043 (by decide :
    checkBase ⟨1956210682400134, 1956210685214902⟩ ⟨259459318135065, 259459318279564⟩ ⟨239165621590277, 239165621856672⟩ = true)

theorem expBase1045 : Contains FixedConstants.scale ⟨259453493405117, 259453493561965⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1045 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239154883417281, 239154883706436⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1045 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1045 (by decide :
    checkBase ⟨1956749906108838, 1956749910049510⟩ ⟨259453493405117, 259453493561965⟩ ⟨239154883417281, 239154883706436⟩ = true)

theorem expBase1046 : Contains FixedConstants.scale ⟨259450585277516, 259450585422295⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1046 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239149522232813, 239149522499715⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1046 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1046 (by decide :
    checkBase ⟨1957019131907688, 1957019134722452⟩ ⟨259450585277516, 259450585422295⟩ ⟨239149522232813, 239149522499715⟩ = true)

theorem expBase1048 : Contains FixedConstants.scale ⟨259444777426693, 259444777595984⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1048 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239138815537338, 239138815849421⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1048 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1048 (by decide :
    checkBase ⟨1957556809983892, 1957556815050456⟩ ⟨259444777426693, 259444777595984⟩ ⟨239138815537338, 239138815849421⟩ = true)

theorem expBase1049 : Contains FixedConstants.scale ⟨259441877729318, 259441877862219⟩
    (Real.exp (-((3 / 256 : ℝ) * Real.log (1049 : ℝ)))) ∧
    Contains FixedConstants.scale ⟨239133470073633, 239133470318630⟩
    (Real.exp (-((3 / 128 : ℝ) * Real.log (1049 : ℝ)))) := by
  exact checkBase_sound FixedIntegerLogs.log1049 (by decide :
    checkBase ⟨1957825266606502, 1957825268295366⟩ ⟨259441877729318, 259441877862219⟩ ⟨239133470073633, 239133470318630⟩ = true)

end F8Direct.FixedExpBase
