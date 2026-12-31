import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit160877 (h : RowsOK allRows) : hits 160877 [601773554,1478070573,2137344519,2725349954] :=
  quick_ok h (v := 63199) (errs := [(3066409194,1029920),(2157581538,327356),(897914628,972067),(757629884,251468),(776549673,38563),(2300152043,29587),(2775831849,34928),(121555709,705464),(2861418413,26527),(1355609693,40675),(1969033694,88195),(218886294,873187),(3220851114,53323),(382176449,413384)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit216263 (h : RowsOK allRows) : hits 216263 [103366974,583470834,925863059,1536373508,2730577794] :=
  quick_ok h (v := 185894) (errs := [(2756096828,58434),(3057134924,246),(1952030994,123848),(849089694,938804),(1476012183,44216),(301704093,361543),(1556029493,619302),(2415218444,278934),(2473417139,100483),(582653678,27895),(116799228,50264)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit363271 (h : RowsOK allRows) : hits 363271 [111454053] :=
  quick_ok h (v := 129909) (errs := [(469639259,46760),(2029052319,37627),(854851104,155478),(2833334313,351223),(1938234569,29334),(486603653,567908)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit574741 (h : RowsOK allRows) : hits 574741 [2835335823] :=
  quick_ok h (v := 478836) (errs := [(1729128644,1216160),(2587791698,271686),(31579979,1147782),(1479521804,76940),(292512393,161960),(3217707834,32586)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit703121 (h : RowsOK allRows) : hits 703121 [1887542379] :=
  quick_ok h (v := 141631) (errs := [(690134678,402126),(2627936154,78654),(936227028,699235)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1037087 (h : RowsOK allRows) : hits 1037087 [2102856698] :=
  quick_ok h (v := 5422) (errs := [(1174663833,714164),(571079199,64520)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1502021 (h : RowsOK allRows) : hits 1502021 [3126503643] :=
  quick_ok h (v := 1222374) (errs := [(838017299,129524)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2145131 (h : RowsOK allRows) : hits 2145131 [2517598368] :=
  quick_ok h (v := 1829326) (errs := [(629631009,459248),(1950085179,30678)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2856923 (h : RowsOK allRows) : hits 2856923 [1109583543] :=
  quick_ok h (v := 383682) (errs := [(1971035948,462822)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit4128031 (h : RowsOK allRows) : hits 4128031 [589569659] :=
  quick_ok h (v := 2420596) (errs := [(3103540538,934244)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit5601923 (h : RowsOK allRows) : hits 5601923 [208626758] :=
  quick_ok h (v := 4266826) (errs := [(992895978,934699)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit7839157 (h : RowsOK allRows) : hits 7839157 [2285781449] :=
  quick_ok h (v := 7248414) (errs := []) (by decide) (by decide) (by decide +kernel)

end JD4
end
