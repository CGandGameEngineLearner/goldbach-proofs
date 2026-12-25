import Mathlib
import Conjectures.GaussianBeal.SeventeenTwice.STLocal
namespace ST.Cb
open NumberField
namespace F149
def vs0 : List (Rep ⟨1,0⟩ ⟨75,7⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1695,-234⟩,⟨-6,130⟩,⟨-450,-318⟩⟩,⟨75,-38⟩,⟨⟨1695,-234⟩,⟨-6,130⟩,⟨-450,-318⟩⟩,⟨2,40⟩⟩,⟨⟨⟨-10817,-4230⟩,⟨-719,-319⟩,⟨-2056,-1083⟩⟩,⟨132,163⟩,⟨⟨-10817,-4230⟩,⟨-719,-319⟩,⟨-2056,-1083⟩⟩,⟨50,-103⟩⟩,⟨⟨⟨-23229,-12924⟩,⟨-1241,-1392⟩,⟨-7098,-4240⟩⟩,⟨373,108⟩,⟨⟨-23229,-12924⟩,⟨-1241,-1392⟩,⟨-7098,-4240⟩⟩,⟨82,68⟩⟩,⟨⟨⟨-1910,39⟩,⟨51,27⟩,⟨-33,-504⟩⟩,⟨37,18⟩,⟨⟨-1910,39⟩,⟨51,27⟩,⟨-33,-504⟩⟩,⟨-8,-33⟩⟩,⟨⟨⟨-12723,-6846⟩,⟨743,-421⟩,⟨107,3396⟩⟩,⟨158,17⟩,⟨⟨-12723,-6846⟩,⟨743,-421⟩,⟨107,3396⟩⟩,⟨32,-4⟩⟩,⟨⟨⟨-696,2991⟩,⟨152,-71⟩,⟨-518,-437⟩⟩,⟨-26,-35⟩,⟨⟨-696,2991⟩,⟨152,-71⟩,⟨-518,-437⟩⟩,⟨-19,1⟩⟩,⟨⟨⟨3338,-13823⟩,⟨110,-820⟩,⟨474,-3293⟩⟩,⟨95,-22⟩,⟨⟨3338,-13823⟩,⟨110,-820⟩,⟨474,-3293⟩⟩,⟨60,-5⟩⟩,⟨⟨⟨-4147,-6028⟩,⟨443,-79⟩,⟨-493,1654⟩⟩,⟨-58,-77⟩,⟨⟨-4147,-6028⟩,⟨443,-79⟩,⟨-493,1654⟩⟩,⟨-21,-7⟩⟩,⟨⟨⟨-108039,125950⟩,⟨-3851,-9034⟩,⟨40106,4271⟩⟩,⟨49,60⟩,⟨⟨-108039,125950⟩,⟨-3851,-9034⟩,⟨40106,4271⟩⟩,⟨36,-12⟩⟩,⟨⟨⟨-1836,3399⟩,⟨233,238⟩,⟨404,-776⟩⟩,⟨-172,-33⟩,⟨⟨-1836,3399⟩,⟨233,238⟩,⟨404,-776⟩⟩,⟨-46,-1⟩⟩,⟨⟨⟨1939,434⟩,⟨-69,78⟩,⟨-146,-406⟩⟩,⟨-33,20⟩,⟨⟨1939,434⟩,⟨-69,78⟩,⟨-146,-406⟩⟩,⟨22,5⟩⟩,⟨⟨⟨-2204,721⟩,⟨25,161⟩,⟨547,-807⟩⟩,⟨-66,89⟩,⟨⟨-2204,721⟩,⟨25,161⟩,⟨547,-807⟩⟩,⟨26,57⟩⟩,⟨⟨⟨-2003,-1580⟩,⟨132,-58⟩,⟨-71,614⟩⟩,⟨-12,-25⟩,⟨⟨-2003,-1580⟩,⟨132,-58⟩,⟨-71,614⟩⟩,⟨-7,8⟩⟩,⟨⟨⟨1211,1296⟩,⟨169,64⟩,⟨520,658⟩⟩,⟨-71,4⟩,⟨⟨1211,1296⟩,⟨169,64⟩,⟨520,658⟩⟩,⟨-18,-28⟩⟩,⟨⟨⟨142,-215⟩,⟨2,9⟩,⟨-36,7⟩⟩,⟨-6,-19⟩,⟨⟨142,-215⟩,⟨2,9⟩,⟨-36,7⟩⟩,⟨3,-5⟩⟩,⟨⟨⟨837,-4328⟩,⟨159,169⟩,⟨-812,303⟩⟩,⟨-54,-11⟩,⟨⟨837,-4328⟩,⟨159,169⟩,⟨-812,303⟩⟩,⟨-25,9⟩⟩,⟨⟨⟨-699,1382⟩,⟨-79,125⟩,⟨-86,592⟩⟩,⟨-11,50⟩,⟨⟨-699,1382⟩,⟨-79,125⟩,⟨-86,592⟩⟩,⟨21,-21⟩⟩,⟨⟨⟨-4196,13817⟩,⟨-194,-345⟩,⟨3073,1171⟩⟩,⟨-40,-221⟩,⟨⟨-4196,13817⟩,⟨-194,-345⟩,⟨3073,1171⟩⟩,⟨80,-78⟩⟩,⟨⟨⟨2100,-559⟩,⟨16,19⟩,⟨152,90⟩⟩,⟨100,-19⟩,⟨⟨2100,-559⟩,⟨16,19⟩,⟨152,90⟩⟩,⟨30,10⟩⟩,⟨⟨⟨1226,1667⟩,⟨78,56⟩,⟨416,338⟩⟩,⟨38,37⟩,⟨⟨1226,1667⟩,⟨78,56⟩,⟨416,338⟩⟩,⟨-15,0⟩⟩,⟨⟨⟨946,-12107⟩,⟨-595,331⟩,⟨2420,1553⟩⟩,⟨-1,4⟩,⟨⟨946,-12107⟩,⟨-595,331⟩,⟨2420,1553⟩⟩,⟨1,1⟩⟩,⟨⟨⟨-607,-742⟩,⟨-46,62⟩,⟨346,-89⟩⟩,⟨32,-25⟩,⟨⟨-607,-742⟩,⟨-46,62⟩,⟨346,-89⟩⟩,⟨-6,-18⟩⟩,⟨⟨⟨350,469⟩,⟨15,-27⟩,⟨-156,2⟩⟩,⟨-10,19⟩,⟨⟨350,469⟩,⟨15,-27⟩,⟨-156,2⟩⟩,⟨2,8⟩⟩,⟨⟨⟨-11547,13276⟩,⟨-181,-918⟩,⟨3071,667⟩⟩,⟨193,32⟩,⟨⟨-11547,13276⟩,⟨-181,-918⟩,⟨3071,667⟩⟩,⟨29,25⟩⟩,⟨⟨⟨-21350,-14153⟩,⟨-1247,-735⟩,⟨-5138,-3191⟩⟩,⟨31,-90⟩,⟨⟨-21350,-14153⟩,⟨-1247,-735⟩,⟨-5138,-3191⟩⟩,⟨43,-10⟩⟩,⟨⟨⟨-2837,502⟩,⟨276,143⟩,⟨674,-1179⟩⟩,⟨-53,-30⟩,⟨⟨-2837,502⟩,⟨276,143⟩,⟨674,-1179⟩⟩,⟨-6,-1⟩⟩,⟨⟨⟨50,-1357⟩,⟨-5,-75⟩,⟨-1,-308⟩⟩,⟨-1,0⟩,⟨⟨50,-1357⟩,⟨-5,-75⟩,⟨-1,-308⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1283,-2772⟩,⟨-3,-39⟩,⟨-597,-140⟩⟩,⟨-10,-69⟩,⟨⟨-1283,-2772⟩,⟨-3,-39⟩,⟨-597,-140⟩⟩,⟨3,-24⟩⟩,⟨⟨⟨1274,1579⟩,⟨-53,65⟩,⟨129,-151⟩⟩,⟨48,7⟩,⟨⟨1274,1579⟩,⟨-53,65⟩,⟨129,-151⟩⟩,⟨-5,5⟩⟩,⟨⟨⟨3703,-2846⟩,⟨14,259⟩,⟨-1003,-529⟩⟩,⟨-55,-68⟩,⟨⟨3703,-2846⟩,⟨14,259⟩,⟨-1003,-529⟩⟩,⟨43,18⟩⟩,⟨⟨⟨-16978,-8433⟩,⟨-1174,338⟩,⟨9285,282⟩⟩,⟨51,-346⟩,⟨⟨-16978,-8433⟩,⟨-1174,338⟩,⟨9285,282⟩⟩,⟨-33,-65⟩⟩,⟨⟨⟨49984,-2437⟩,⟨-1564,-2190⟩,⟨-4619,10513⟩⟩,⟨108,-55⟩,⟨⟨49984,-2437⟩,⟨-1564,-2190⟩,⟨-4619,10513⟩⟩,⟨-33,-21⟩⟩,⟨⟨⟨-2266,7297⟩,⟨442,-54⟩,⟨-1036,-1297⟩⟩,⟨99,46⟩,⟨⟨-2266,7297⟩,⟨442,-54⟩,⟨-1036,-1297⟩⟩,⟨-44,-78⟩⟩,⟨⟨⟨4284,4915⟩,⟨-355,92⟩,⟨460,-1473⟩⟩,⟨-10,-17⟩,⟨⟨4284,4915⟩,⟨-355,92⟩,⟨460,-1473⟩⟩,⟨5,-6⟩⟩,⟨⟨⟨3411,-6350⟩,⟨163,-387⟩,⟨675,-1549⟩⟩,⟨-43,-8⟩,⟨⟨3411,-6350⟩,⟨163,-387⟩,⟨675,-1549⟩⟩,⟨-14,15⟩⟩,⟨⟨⟨130,1255⟩,⟨-23,-4⟩,⟨246,21⟩⟩,⟨18,-23⟩,⟨⟨130,1255⟩,⟨-23,-4⟩,⟨246,21⟩⟩,⟨-9,4⟩⟩,⟨⟨⟨454,-2179⟩,⟨-97,87⟩,⟨329,164⟩⟩,⟨-29,6⟩,⟨⟨454,-2179⟩,⟨-97,87⟩,⟨329,164⟩⟩,⟨16,15⟩⟩,⟨⟨⟨892,161⟩,⟨-30,48⟩,⟨-105,-184⟩⟩,⟨-9,10⟩,⟨⟨892,161⟩,⟨-30,48⟩,⟨-105,-184⟩⟩,⟨-2,0⟩⟩,⟨⟨⟨678,-1071⟩,⟨38,-59⟩,⟨146,-236⟩⟩,⟨-10,21⟩,⟨⟨678,-1071⟩,⟨38,-59⟩,⟨146,-236⟩⟩,⟨4,4⟩⟩,⟨⟨⟨325,-3554⟩,⟨173,106⟩,⟨-754,389⟩⟩,⟨-19,4⟩,⟨⟨325,-3554⟩,⟨173,106⟩,⟨-754,389⟩⟩,⟨3,-1⟩⟩,⟨⟨⟨-500,1101⟩,⟨67,-9⟩,⟨-174,-236⟩⟩,⟨4,15⟩,⟨⟨-500,1101⟩,⟨67,-9⟩,⟨-174,-236⟩⟩,⟨-2,-4⟩⟩,⟨⟨⟨-22042,-13843⟩,⟨1588,-757⟩,⟨595,7437⟩⟩,⟨74,155⟩,⟨⟨-22042,-13843⟩,⟨1588,-757⟩,⟨595,7437⟩⟩,⟨-14,-40⟩⟩,⟨⟨⟨5035,-654⟩,⟨252,-54⟩,⟨1133,-339⟩⟩,⟨-25,-74⟩,⟨⟨5035,-654⟩,⟨252,-54⟩,⟨1133,-339⟩⟩,⟨-18,-13⟩⟩,⟨⟨⟨-1312,-547⟩,⟨-121,165⟩,⟨764,233⟩⟩,⟨5,144⟩,⟨⟨-1312,-547⟩,⟨-121,165⟩,⟨764,233⟩⟩,⟨14,58⟩⟩,⟨⟨⟨128,189⟩,⟨8,11⟩,⟨35,46⟩⟩,⟨8,5⟩,⟨⟨128,189⟩,⟨8,11⟩,⟨35,46⟩⟩,⟨-5,-1⟩⟩,⟨⟨⟨-3895,-3452⟩,⟨189,11⟩,⟨71,687⟩⟩,⟨107,-30⟩,⟨⟨-3895,-3452⟩,⟨189,11⟩,⟨71,687⟩⟩,⟨-17,-43⟩⟩,⟨⟨⟨15520,-41157⟩,⟨664,-2433⟩,⟨3446,-10188⟩⟩,⟨-120,-121⟩,⟨⟨15520,-41157⟩,⟨664,-2433⟩,⟨3446,-10188⟩⟩,⟨75,55⟩⟩,⟨⟨⟨-63913,33616⟩,⟨-525,1207⟩,⟨-12785,-2644⟩⟩,⟨-628,-13⟩,⟨⟨-63913,33616⟩,⟨-525,1207⟩,⟨-12785,-2644⟩⟩,⟨-10,382⟩⟩,⟨⟨⟨26972,-17601⟩,⟨-1729,1440⟩,⟨1233,-1489⟩⟩,⟨-40,93⟩,⟨⟨26972,-17601⟩,⟨-1729,1440⟩,⟨1233,-1489⟩⟩,⟨8,25⟩⟩,⟨⟨⟨2069,-462⟩,⟨-155,-37⟩,⟨162,293⟩⟩,⟨30,47⟩,⟨⟨2069,-462⟩,⟨-155,-37⟩,⟨162,293⟩⟩,⟨25,2⟩⟩,⟨⟨⟨6282,-6503⟩,⟨-102,134⟩,⟨-765,1038⟩⟩,⟨105,142⟩,⟨⟨6282,-6503⟩,⟨-102,134⟩,⟨-765,1038⟩⟩,⟨36,27⟩⟩,⟨⟨⟨4705,2842⟩,⟨-260,166⟩,⟨-14,-1307⟩⟩,⟨20,11⟩,⟨⟨4705,2842⟩,⟨-260,166⟩,⟨-14,-1307⟩⟩,⟨1,-5⟩⟩,⟨⟨⟨12196,8875⟩,⟨109,-477⟩,⟨-217,2762⟩⟩,⟨247,218⟩,⟨⟨12196,8875⟩,⟨109,-477⟩,⟨-217,2762⟩⟩,⟨-77,37⟩⟩,⟨⟨⟨-205,26172⟩,⟨-1237,-730⟩,⟨5590,-2846⟩⟩,⟨-5,186⟩,⟨⟨-205,26172⟩,⟨-1237,-730⟩,⟨5590,-2846⟩⟩,⟨6,17⟩⟩,⟨⟨⟨-952,-5795⟩,⟨-14,362⟩,⟨469,-245⟩⟩,⟨-140,19⟩,⟨⟨-952,-5795⟩,⟨-14,362⟩,⟨469,-245⟩⟩,⟨11,9⟩⟩,⟨⟨⟨-36,-2469⟩,⟨-26,-178⟩,⟨141,-688⟩⟩,⟨-73,-32⟩,⟨⟨-36,-2469⟩,⟨-26,-178⟩,⟨141,-688⟩⟩,⟨16,25⟩⟩,⟨⟨⟨9048,-103⟩,⟨502,24⟩,⟨2353,59⟩⟩,⟨-40,31⟩,⟨⟨9048,-103⟩,⟨502,24⟩,⟨2353,59⟩⟩,⟨15,4⟩⟩,⟨⟨⟨3277,-5658⟩,⟨158,-316⟩,⟨692,-1347⟩⟩,⟨46,-31⟩,⟨⟨3277,-5658⟩,⟨158,-316⟩,⟨692,-1347⟩⟩,⟨-36,-1⟩⟩,⟨⟨⟨-4577,1822⟩,⟨-259,127⟩,⟨-1122,458⟩⟩,⟨43,18⟩,⟨⟨-4577,1822⟩,⟨-259,127⟩,⟨-1122,458⟩⟩,⟨-24,-12⟩⟩,⟨⟨⟨-9068,4467⟩,⟨494,234⟩,⟨-91,-2522⟩⟩,⟨-39,14⟩,⟨⟨-9068,4467⟩,⟨494,234⟩,⟨-91,-2522⟩⟩,⟨-37,-17⟩⟩,⟨⟨⟨356,-4831⟩,⟨-268,154⟩,⟨984,772⟩⟩,⟨44,-41⟩,⟨⟨356,-4831⟩,⟨-268,154⟩,⟨984,772⟩⟩,⟨1,6⟩⟩,⟨⟨⟨44805,27622⟩,⟨-3831,170⟩,⟨5397,-6415⟩⟩,⟨25,218⟩,⟨⟨44805,27622⟩,⟨-3831,170⟩,⟨5397,-6415⟩⟩,⟨71,-54⟩⟩,⟨⟨⟨-84,289⟩,⟨-4,24⟩,⟨12,76⟩⟩,⟨-20,-17⟩,⟨⟨-84,289⟩,⟨-4,24⟩,⟨12,76⟩⟩,⟨13,7⟩⟩,⟨⟨⟨-4948,1477⟩,⟨80,0⟩,⟨-1045,-1129⟩⟩,⟨-104,131⟩,⟨⟨-4948,1477⟩,⟨80,0⟩,⟨-1045,-1129⟩⟩,⟨-50,-10⟩⟩,⟨⟨⟨9778,20739⟩,⟨-1150,-276⟩,⟨2351,-3517⟩⟩,⟨-22,-95⟩,⟨⟨9778,20739⟩,⟨-1150,-276⟩,⟨2351,-3517⟩⟩,⟨0,-27⟩⟩,⟨⟨⟨-7128,-957⟩,⟨-400,-29⟩,⟨-1686,-184⟩⟩,⟨0,31⟩,⟨⟨-7128,-957⟩,⟨-400,-29⟩,⟨-1686,-184⟩⟩,⟨-11,-6⟩⟩,⟨⟨⟨4170,-365⟩,⟨45,210⟩,⟨-875,-782⟩⟩,⟨4,135⟩,⟨⟨4170,-365⟩,⟨45,210⟩,⟨-875,-782⟩⟩,⟨25,20⟩⟩,⟨⟨⟨-263,3114⟩,⟨-7,178⟩,⟨-36,757⟩⟩,⟨-3,-20⟩,⟨⟨-263,3114⟩,⟨-7,178⟩,⟨-36,757⟩⟩,⟨8,-7⟩⟩,⟨⟨⟨147,-3754⟩,⟨129,4⟩,⟨-529,39⟩⟩,⟨51,-26⟩,⟨⟨147,-3754⟩,⟨129,4⟩,⟨-529,39⟩⟩,⟨17,27⟩⟩,⟨⟨⟨-293,-496⟩,⟨-120,-49⟩,⟨-346,251⟩⟩,⟨-63,50⟩,⟨⟨-293,-496⟩,⟨-120,-49⟩,⟨-346,251⟩⟩,⟨54,-3⟩⟩,⟨⟨⟨21122,-14137⟩,⟨-1023,-277⟩,⟨-1601,-10465⟩⟩,⟨-184,-229⟩,⟨⟨21122,-14137⟩,⟨-1023,-277⟩,⟨-1601,-10465⟩⟩,⟨30,-260⟩⟩,⟨⟨⟨-12547,-698⟩,⟨1284,-762⟩,⟨-2546,3122⟩⟩,⟨1,90⟩,⟨⟨-12547,-698⟩,⟨1284,-762⟩,⟨-2546,3122⟩⟩,⟨15,-42⟩⟩,⟨⟨⟨605,1224⟩,⟨109,102⟩,⟨448,108⟩⟩,⟨-43,38⟩,⟨⟨605,1224⟩,⟨109,102⟩,⟨448,108⟩⟩,⟨6,0⟩⟩,⟨⟨⟨2304,1213⟩,⟨-9,-145⟩,⟨-497,320⟩⟩,⟨31,4⟩,⟨⟨2304,1213⟩,⟨-9,-145⟩,⟨-497,320⟩⟩,⟨-7,13⟩⟩,⟨⟨⟨-20346,-8085⟩,⟨-541,-41⟩,⟨-5809,991⟩⟩,⟨-136,-321⟩,⟨⟨-20346,-8085⟩,⟨-541,-41⟩,⟨-5809,991⟩⟩,⟨-8,73⟩⟩,⟨⟨⟨-316,-275⟩,⟨-3,16⟩,⟨51,-58⟩⟩,⟨-20,-21⟩,⟨⟨-316,-275⟩,⟨-3,16⟩,⟨51,-58⟩⟩,⟨-3,1⟩⟩,⟨⟨⟨39,590⟩,⟨-44,-78⟩,⟨130,206⟩⟩,⟨59,-14⟩,⟨⟨39,590⟩,⟨-44,-78⟩,⟨130,206⟩⟩,⟨-12,-10⟩⟩,⟨⟨⟨12255,-12390⟩,⟨-959,-191⟩,⟨1214,3954⟩⟩,⟨-13,-18⟩,⟨⟨12255,-12390⟩,⟨-959,-191⟩,⟨1214,3954⟩⟩,⟨3,3⟩⟩,⟨⟨⟨-545,3756⟩,⟨6,324⟩,⟨-521,1139⟩⟩,⟨-45,-104⟩,⟨⟨-545,3756⟩,⟨6,324⟩,⟨-521,1139⟩⟩,⟨15,-69⟩⟩,⟨⟨⟨-796,-225⟩,⟨129,-21⟩,⟨185,552⟩⟩,⟨19,70⟩,⟨⟨-796,-225⟩,⟨129,-21⟩,⟨185,552⟩⟩,⟨24,12⟩⟩,⟨⟨⟨124,-7445⟩,⟨299,4⟩,⟨-1253,344⟩⟩,⟨-76,149⟩,⟨⟨124,-7445⟩,⟨299,4⟩,⟨-1253,344⟩⟩,⟨23,29⟩⟩,⟨⟨⟨-1111,230⟩,⟨28,47⟩,⟨-47,-174⟩⟩,⟨-61,-16⟩,⟨⟨-1111,230⟩,⟨28,47⟩,⟨-47,-174⟩⟩,⟨3,22⟩⟩,⟨⟨⟨-34560,-11215⟩,⟨-2233,-426⟩,⟨-9322,-2880⟩⟩,⟨202,183⟩,⟨⟨-34560,-11215⟩,⟨-2233,-426⟩,⟨-9322,-2880⟩⟩,⟨54,-35⟩⟩,⟨⟨⟨2775,478⟩,⟨5,-155⟩,⟨-392,112⟩⟩,⟨103,-10⟩,⟨⟨2775,478⟩,⟨5,-155⟩,⟨-392,112⟩⟩,⟨43,44⟩⟩,⟨⟨⟨980,-401⟩,⟨-36,-38⟩,⟨37,48⟩⟩,⟨-59,-34⟩,⟨⟨980,-401⟩,⟨-36,-38⟩,⟨37,48⟩⟩,⟨-1,11⟩⟩,⟨⟨⟨5473,-2028⟩,⟨-261,-192⟩,⟨-189,1366⟩⟩,⟨-19,30⟩,⟨⟨5473,-2028⟩,⟨-261,-192⟩,⟨-189,1366⟩⟩,⟨-11,9⟩⟩,⟨⟨⟨-792,-5751⟩,⟨-118,-254⟩,⟨-407,-925⟩⟩,⟨-132,23⟩,⟨⟨-792,-5751⟩,⟨-118,-254⟩,⟨-407,-925⟩⟩,⟨-30,-8⟩⟩,⟨⟨⟨-32361,-25540⟩,⟨-2034,-1353⟩,⟨-7795,-5276⟩⟩,⟨-233,-120⟩,⟨⟨-32361,-25540⟩,⟨-2034,-1353⟩,⟨-7795,-5276⟩⟩,⟨-126,8⟩⟩,⟨⟨⟨3047,-2356⟩,⟨176,-128⟩,⟨786,-597⟩⟩,⟨-18,5⟩,⟨⟨3047,-2356⟩,⟨176,-128⟩,⟨786,-597⟩⟩,⟨11,7⟩⟩,⟨⟨⟨-1019,-194⟩,⟨-40,-23⟩,⟨-179,76⟩⟩,⟨-51,34⟩,⟨⟨-1019,-194⟩,⟨-40,-23⟩,⟨-179,76⟩⟩,⟨-4,9⟩⟩,⟨⟨⟨-58400,-2921⟩,⟨1615,-2800⟩,⟨6493,12272⟩⟩,⟨88,13⟩,⟨⟨-58400,-2921⟩,⟨1615,-2800⟩,⟨6493,12272⟩⟩,⟨-4,-27⟩⟩,⟨⟨⟨3052,2427⟩,⟨68,-664⟩,⟨-2026,-120⟩⟩,⟨-116,-211⟩,⟨⟨3052,2427⟩,⟨68,-664⟩,⟨-2026,-120⟩⟩,⟨33,-81⟩⟩,⟨⟨⟨1549,2246⟩,⟨169,160⟩,⟨818,99⟩⟩,⟨-81,106⟩,⟨⟨1549,2246⟩,⟨169,160⟩,⟨818,99⟩⟩,⟨36,-67⟩⟩,⟨⟨⟨-4628,6833⟩,⟨-229,-403⟩,⟨1959,80⟩⟩,⟨1,6⟩,⟨⟨-4628,6833⟩,⟨-229,-403⟩,⟨1959,80⟩⟩,⟨2,-2⟩⟩,⟨⟨⟨-2797,-6912⟩,⟨421,30⟩,⟨-1042,1457⟩⟩,⟨-45,-22⟩,⟨⟨-2797,-6912⟩,⟨421,30⟩,⟨-1042,1457⟩⟩,⟨24,6⟩⟩,⟨⟨⟨3632,-3769⟩,⟨118,-195⟩,⟨-1474,1731⟩⟩,⟨4,159⟩,⟨⟨3632,-3769⟩,⟨118,-195⟩,⟨-1474,1731⟩⟩,⟨2,-50⟩⟩,⟨⟨⟨-196,14819⟩,⟨-816,-348⟩,⟨2755,-1979⟩⟩,⟨108,-55⟩,⟨⟨-196,14819⟩,⟨-816,-348⟩,⟨2755,-1979⟩⟩,⟨-34,-2⟩⟩,⟨⟨⟨765,-950⟩,⟨87,-46⟩,⟨285,-12⟩⟩,⟨-39,-56⟩,⟨⟨765,-950⟩,⟨87,-46⟩,⟨285,-12⟩⟩,⟨5,13⟩⟩,⟨⟨⟨-2447,-1674⟩,⟨155,-49⟩,⟨-20,558⟩⟩,⟨29,-66⟩,⟨⟨-2447,-1674⟩,⟨155,-49⟩,⟨-20,558⟩⟩,⟨-18,-24⟩⟩,⟨⟨⟨12667,4642⟩,⟨-145,-728⟩,⟨-2516,2087⟩⟩,⟨41,14⟩,⟨⟨12667,4642⟩,⟨-145,-728⟩,⟨-2516,2087⟩⟩,⟨-17,-19⟩⟩,⟨⟨⟨30934,-635⟩,⟨181,919⟩,⟨-3280,-2230⟩⟩,⟨-338,-317⟩,⟨⟨30934,-635⟩,⟨181,919⟩,⟨-3280,-2230⟩⟩,⟨57,39⟩⟩,⟨⟨⟨1950,-167⟩,⟨87,-139⟩,⟨457,-3⟩⟩,⟨-24,125⟩,⟨⟨1950,-167⟩,⟨87,-139⟩,⟨457,-3⟩⟩,⟨-2,4⟩⟩,⟨⟨⟨-123,-1216⟩,⟨99,36⟩,⟨-375,130⟩⟩,⟨29,-34⟩,⟨⟨-123,-1216⟩,⟨99,36⟩,⟨-375,130⟩⟩,⟨0,-4⟩⟩,⟨⟨⟨179,2846⟩,⟨-41,264⟩,⟨-469,658⟩⟩,⟨71,36⟩,⟨⟨179,2846⟩,⟨-41,264⟩,⟨-469,658⟩⟩,⟨21,0⟩⟩,⟨⟨⟨-15762,1031⟩,⟨552,690⟩,⟨1517,-3496⟩⟩,⟨-49,-54⟩,⟨⟨-15762,1031⟩,⟨552,690⟩,⟨1517,-3496⟩⟩,⟨5,-23⟩⟩,⟨⟨⟨-221,1760⟩,⟨14,43⟩,⟨-15,219⟩⟩,⟨37,70⟩,⟨⟨-221,1760⟩,⟨14,43⟩,⟨-15,219⟩⟩,⟨24,-34⟩⟩,⟨⟨⟨-15700,-20783⟩,⟨-1130,-871⟩,⟨-2409,-2930⟩⟩,⟨340,-67⟩,⟨⟨-15700,-20783⟩,⟨-1130,-871⟩,⟨-2409,-2930⟩⟩,⟨-196,-126⟩⟩,⟨⟨⟨8104,8951⟩,⟨32,172⟩,⟨2011,572⟩⟩,⟨-143,-210⟩,⟨⟨8104,8951⟩,⟨32,172⟩,⟨2011,572⟩⟩,⟨108,-2⟩⟩,⟨⟨⟨-19384,-33063⟩,⟨1611,331⟩,⟨-2475,7092⟩⟩,⟨361,-154⟩,⟨⟨-19384,-33063⟩,⟨1611,331⟩,⟨-2475,7092⟩⟩,⟨-187,-39⟩⟩,⟨⟨⟨1202,-1801⟩,⟨-154,58⟩,⟨-754,-914⟩⟩,⟨2,77⟩,⟨⟨1202,-1801⟩,⟨-154,58⟩,⟨-754,-914⟩⟩,⟨-16,11⟩⟩,⟨⟨⟨-12364,-3395⟩,⟨-704,-153⟩,⟨-2967,-725⟩⟩,⟨16,-41⟩,⟨⟨-12364,-3395⟩,⟨-704,-153⟩,⟨-2967,-725⟩⟩,⟨33,-20⟩⟩,⟨⟨⟨-3164,2661⟩,⟨-186,209⟩,⟨-597,835⟩⟩,⟨34,49⟩,⟨⟨-3164,2661⟩,⟨-186,209⟩,⟨-597,835⟩⟩,⟨-1,16⟩⟩,⟨⟨⟨2730,3287⟩,⟨45,117⟩,⟨217,1076⟩⟩,⟨-41,76⟩,⟨⟨2730,3287⟩,⟨45,117⟩,⟨217,1076⟩⟩,⟨66,-7⟩⟩,⟨⟨⟨5985,-3704⟩,⟨309,-225⟩,⟨1458,-1042⟩⟩,⟨-47,88⟩,⟨⟨5985,-3704⟩,⟨309,-225⟩,⟨1458,-1042⟩⟩,⟨-17,-21⟩⟩,⟨⟨⟨3194,-10779⟩,⟨445,441⟩,⟨-2518,692⟩⟩,⟨-54,59⟩,⟨⟨3194,-10779⟩,⟨445,441⟩,⟨-2518,692⟩⟩,⟨-65,8⟩⟩,⟨⟨⟨-1234,1039⟩,⟨86,25⟩,⟨-82,-372⟩⟩,⟨6,-1⟩,⟨⟨-1234,1039⟩,⟨86,25⟩,⟨-82,-372⟩⟩,⟨0,-2⟩⟩,⟨⟨⟨-785,4378⟩,⟨229,-99⟩,⟨-826,-654⟩⟩,⟨3,-2⟩,⟨⟨-785,4378⟩,⟨229,-99⟩,⟨-826,-654⟩⟩,⟨-2,-1⟩⟩,⟨⟨⟨-2143,3384⟩,⟨172,-28⟩,⟨-257,-734⟩⟩,⟨-64,15⟩,⟨⟨-2143,3384⟩,⟨172,-28⟩,⟨-257,-734⟩⟩,⟨2,14⟩⟩,⟨⟨⟨14816,-1627⟩,⟨-745,-403⟩,⟨-50,2815⟩⟩,⟨149,-196⟩,⟨⟨14816,-1627⟩,⟨-745,-403⟩,⟨-50,2815⟩⟩,⟨89,-41⟩⟩,⟨⟨⟨-2046,-20801⟩,⟨-473,-744⟩,⟨-2032,-6049⟩⟩,⟨332,95⟩,⟨⟨-2046,-20801⟩,⟨-473,-744⟩,⟨-2032,-6049⟩⟩,⟨79,88⟩⟩,⟨⟨⟨-7862,-1233⟩,⟨236,428⟩,⟨1327,-1626⟩⟩,⟨-43,-48⟩,⟨⟨-7862,-1233⟩,⟨236,428⟩,⟨1327,-1626⟩⟩,⟨11,-24⟩⟩,⟨⟨⟨9804,23835⟩,⟨996,-827⟩,⟨-6717,-1882⟩⟩,⟨-32,263⟩,⟨⟨9804,23835⟩,⟨996,-827⟩,⟨-6717,-1882⟩⟩,⟨-42,100⟩⟩,⟨⟨⟨-13271,9330⟩,⟨834,-14⟩,⟨-1172,-1852⟩⟩,⟨-27,278⟩,⟨⟨-13271,9330⟩,⟨834,-14⟩,⟨-1172,-1852⟩⟩,⟨105,-87⟩⟩,⟨⟨⟨-10704,-4895⟩,⟨512,-415⟩,⟨351,2765⟩⟩,⟨24,-5⟩,⟨⟨-10704,-4895⟩,⟨512,-415⟩,⟨351,2765⟩⟩,⟨-8,-9⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨75,7⟩) ⟨75,7⟩ ⟨2167228500,1088144932⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectMore _ (⟨53,59,79⟩ : Place 281) (⟨228,136,97⟩ : Place 281) (⟨20,337,241⟩ : Place 401) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 125, (test left ⟨75,7⟩ ⟨2167228500,1088144932⟩ (picked vs0 i).w && test right ⟨75,7⟩ ⟨2167228500,1088144932⟩ (picked vs0 i).w) = true → i.val ∈ [0, 7, 14, 16, 23, 26, 33, 35, 42, 49, 77, 79, 81, 84, 86, 88, 90, 93, 95, 97] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (scalarRule _ _ (by decide))
  case hb => exact cpCert ⟨1,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut7 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨7,by decide⟩).t) (picked vs0 ⟨7,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨-325559591,75235756⟩,⟨-282080932,-567630839⟩,⟨-484321380,-404940167⟩⟩ 190545
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-80,112⟩,⟨-12,-535⟩,⟨-524,-217⟩⟩ ⟨⟨-164,-803⟩,⟨-498,712⟩,⟨-927,-768⟩⟩ ⟨⟨-390,-1117⟩,⟨-97,-1043⟩,⟨598,1013⟩⟩ ⟨-181,37⟩ ⟨-250,493⟩ ⟨-25,-95⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-769909711,380138000⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut14 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨14,by decide⟩).t) (picked vs0 ⟨14,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨-715522949,918669514⟩,⟨-261648451,-25709974⟩,⟨-607713589,134868373⟩⟩ 159460
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-791,180⟩,⟨-755,610⟩,⟨-461,245⟩⟩ ⟨⟨2,-718⟩,⟨-449,499⟩,⟨684,443⟩⟩ ⟨⟨164,451⟩,⟨-1287,276⟩,⟨358,-583⟩⟩ ⟨604,94⟩ ⟨-23,156⟩ ⟨-131,-85⟩ (by decide +kernel))
  case hb => exact cpCert ⟨542282093,-525941380⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut16 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨16,by decide⟩).t) (picked vs0 ⟨16,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨-936776046,736683307⟩,⟨-1216421844,279412821⟩,⟨290827092,1072598103⟩⟩ 145648
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-132,-65⟩,⟨143,-121⟩,⟨905,-32⟩⟩ ⟨⟨809,31⟩,⟨-535,-98⟩,⟨-262,-315⟩⟩ ⟨⟨284,-1026⟩,⟨1355,-2353⟩,⟨-125,-447⟩⟩ ⟨-349,327⟩ ⟨-31,89⟩ ⟨-1539,746⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-20148823,-930850624⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut23 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨23,by decide⟩).t) (picked vs0 ⟨23,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨119244454,1085709791⟩,⟨1380598271,-377032607⟩,⟨773601182,-268074924⟩⟩ 67098
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-141,-847⟩,⟨51,-854⟩,⟨37,58⟩⟩ ⟨⟨596,464⟩,⟨-1005,-1155⟩,⟨438,-103⟩⟩ ⟨⟨-707,309⟩,⟨-123,520⟩,⟨-1303,321⟩⟩ ⟨651,-6⟩ ⟨-98,-848⟩ ⟨-476,-368⟩ (by decide +kernel))
  case hb => exact cpCert ⟨293337089,41016400⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut26 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨26,by decide⟩).t) (picked vs0 ⟨26,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨-650382048,-1358591381⟩,⟨-647450046,789719160⟩,⟨79641680,1210371295⟩⟩ 196147
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨783,752⟩,⟨934,205⟩,⟨-345,36⟩⟩ ⟨⟨1484,-567⟩,⟨-8,664⟩,⟨-420,19⟩⟩ ⟨⟨640,157⟩,⟨63,-764⟩,⟨860,-667⟩⟩ ⟨442,-372⟩ ⟨527,-1331⟩ ⟨22,559⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-181423431,-549323616⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut33 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨33,by decide⟩).t) (picked vs0 ⟨33,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨-541664977,288749830⟩,⟨-989894560,637451987⟩,⟨467500996,1350084415⟩⟩ 177739
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-183,372⟩,⟨931,782⟩,⟨571,195⟩⟩ ⟨⟨-508,760⟩,⟨229,796⟩,⟨-1181,-16⟩⟩ ⟨⟨989,370⟩,⟨922,639⟩,⟨-838,174⟩⟩ ⟨-421,-446⟩ ⟨809,-964⟩ ⟨-107,-1141⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-806376411,-205579004⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut35 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨35,by decide⟩).t) (picked vs0 ⟨35,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨-31632981,-19994698⟩,⟨-733582263,-663835743⟩,⟨-1161333349,-88538853⟩⟩ 142086
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-100,-12⟩,⟨-291,-532⟩,⟨-1335,56⟩⟩ ⟨⟨1273,-89⟩,⟨2,489⟩,⟨336,266⟩⟩ ⟨⟨-139,-113⟩,⟨-947,-828⟩,⟨273,-429⟩⟩ ⟨27,641⟩ ⟨250,-165⟩ ⟨-671,241⟩ (by decide +kernel))
  case hb => exact cpCert ⟨758321373,695670884⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut42 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨42,by decide⟩).t) (picked vs0 ⟨42,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨325082780,-647349713⟩,⟨316174380,-481064037⟩,⟨668378596,-945530864⟩⟩ 327800
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-1056,413⟩,⟨4,-105⟩,⟨-788,-37⟩⟩ ⟨⟨-97,4⟩,⟨-1003,-636⟩,⟨420,-444⟩⟩ ⟨⟨-186,377⟩,⟨510,347⟩,⟨1229,902⟩⟩ ⟨-681,25⟩ ⟨-18,-356⟩ ⟨571,722⟩ (by decide +kernel))
  case hb => exact cpCert ⟨1300589169,39125504⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut49 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨49,by decide⟩).t) (picked vs0 ⟨49,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨-660397164,-1206482145⟩,⟨680557075,475702700⟩,⟨-871717024,604075604⟩⟩ 440635
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨45,-81⟩,⟨1195,419⟩,⟨332,-431⟩⟩ ⟨⟨-744,526⟩,⟨410,44⟩,⟨1324,-96⟩⟩ ⟨⟨668,379⟩,⟨-437,112⟩,⟨1072,686⟩⟩ ⟨-442,433⟩ ⟨-558,413⟩ ⟨108,-831⟩ (by decide +kernel))
  case hb => exact cpCert ⟨887218257,609496784⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut77 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨77,by decide⟩).t) (picked vs0 ⟨77,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨-351481429,23597554⟩,⟨220640996,966329166⟩,⟨-295000350,-234485714⟩⟩ 118953
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-264,-410⟩,⟨-417,-186⟩,⟨-724,-552⟩⟩ ⟨⟨-916,464⟩,⟨61,981⟩,⟨-252,-639⟩⟩ ⟨⟨232,1484⟩,⟨-205,-569⟩,⟨78,-715⟩⟩ ⟨41,106⟩ ⟨-254,-195⟩ ⟨275,-47⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-356814747,-123581236⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut79 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨79,by decide⟩).t) (picked vs0 ⟨79,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨448409435,619641124⟩,⟨-273870950,369344838⟩,⟨248284617,702446389⟩⟩ 186303
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-155,-563⟩,⟨-7,-168⟩,⟨599,196⟩⟩ ⟨⟨-689,-281⟩,⟨-285,-22⟩,⟨-367,-192⟩⟩ ⟨⟨-624,116⟩,⟨3062,-2019⟩,⟨-300,354⟩⟩ ⟨5,161⟩ ⟨352,-179⟩ ⟨-594,-56⟩ (by decide +kernel))
  case hb => exact cpCert ⟨1130320213,832703060⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut81 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨81,by decide⟩).t) (picked vs0 ⟨81,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨-970634473,-719586162⟩,⟨614497758,1155810808⟩,⟨-1105155377,131082014⟩⟩ 212476
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨224,-281⟩,⟨952,-572⟩,⟨404,-75⟩⟩ ⟨⟨-180,589⟩,⟨879,312⟩,⟨-626,-217⟩⟩ ⟨⟨-825,1188⟩,⟨191,-20⟩,⟨983,164⟩⟩ ⟨-295,328⟩ ⟨-63,723⟩ ⟨276,179⟩ (by decide +kernel))
  case hb => exact cpCert ⟨637109505,489249160⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut84 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨84,by decide⟩).t) (picked vs0 ⟨84,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨-324812701,-51267838⟩,⟨987653527,222925703⟩,⟨-615520118,618087070⟩⟩ 146798
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨35,-139⟩,⟨-560,821⟩,⟨433,261⟩⟩ ⟨⟨8,-854⟩,⟨-641,183⟩,⟨-777,-55⟩⟩ ⟨⟨504,1150⟩,⟨557,479⟩,⟨-1214,-129⟩⟩ ⟨-527,-281⟩ ⟨10,-101⟩ ⟨390,342⟩ (by decide +kernel))
  case hb => exact cpCert ⟨831772141,-62598268⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut86 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨86,by decide⟩).t) (picked vs0 ⟨86,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨-775058014,4127107⟩,⟨-274143071,1077532181⟩,⟨442222945,-574223478⟩⟩ 89882
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨347,-95⟩,⟨-365,-686⟩,⟨-880,200⟩⟩ ⟨⟨-630,-27⟩,⟨-129,-814⟩,⟨684,-685⟩⟩ ⟨⟨-1259,40⟩,⟨498,-293⟩,⟨-333,722⟩⟩ ⟨-116,195⟩ ⟨461,373⟩ ⟨-139,726⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-1382778247,-25567544⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut88 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨88,by decide⟩).t) (picked vs0 ⟨88,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨-1279794,-1210653895⟩,⟨11906618,169850244⟩,⟨739666159,480750242⟩⟩ 307237
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-235,325⟩,⟨-82,563⟩,⟨-217,-117⟩⟩ ⟨⟨804,-1477⟩,⟨-118,322⟩,⟨-999,-172⟩⟩ ⟨⟨941,555⟩,⟨-476,-673⟩,⟨-1567,-265⟩⟩ ⟨4,87⟩ ⟨125,-1217⟩ ⟨756,-496⟩ (by decide +kernel))
  case hb => exact cpCert ⟨91321809,1018062240⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut90 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨90,by decide⟩).t) (picked vs0 ⟨90,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨-409482808,-567135377⟩,⟨-369577494,170013600⟩,⟨568563551,1423693258⟩⟩ 101921
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-748,217⟩,⟨296,458⟩,⟨-911,-154⟩⟩ ⟨⟨322,-452⟩,⟨1147,109⟩,⟨-666,-360⟩⟩ ⟨⟨-210,778⟩,⟨718,-747⟩,⟨458,-356⟩⟩ ⟨420,-237⟩ ⟨238,-441⟩ ⟨-25,546⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-12563251,-310736052⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut93 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨93,by decide⟩).t) (picked vs0 ⟨93,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨640732298,-359214413⟩,⟨359405315,197495427⟩,⟨-552837496,-495229993⟩⟩ 173892
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-165,661⟩,⟨968,-593⟩,⟨-188,66⟩⟩ ⟨⟨394,-191⟩,⟨-105,314⟩,⟨1503,-340⟩⟩ ⟨⟨730,-459⟩,⟨103,588⟩,⟨-815,834⟩⟩ ⟨-55,366⟩ ⟨99,-472⟩ ⟨342,330⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-335402931,331105068⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut95 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨95,by decide⟩).t) (picked vs0 ⟨95,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨-1332877274,270180499⟩,⟨-538704245,-375667199⟩,⟨-222295946,-417420453⟩⟩ 108325
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨580,179⟩,⟨-850,-368⟩,⟨-838,-45⟩⟩ ⟨⟨867,330⟩,⟨-394,622⟩,⟨-155,-254⟩⟩ ⟨⟨971,-381⟩,⟨385,-676⟩,⟨688,1024⟩⟩ ⟨-355,24⟩ ⟨-61,-371⟩ ⟨-430,-420⟩ (by decide +kernel))
  case hb => exact cpCert ⟨1516231401,-1128328400⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut97 : Reject ⟨75,7⟩ ⟨2167228500,1088144932⟩ (3*(picked vs0 ⟨97,by decide⟩).t) (picked vs0 ⟨97,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨1088144932,-2167228500⟩ ⟨1088144932,-2167228500⟩ ⟨1,0⟩ _ ⟨⟨-424761956,68517977⟩,⟨-1133211042,-420612008⟩,⟨-1367961485,447949637⟩⟩ 214907
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨41,-34⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2837) (n:=7) (j:=839275763960068053482982624) (m:=(⟨41,-34⟩:G)^5) (by decide) (by decide) (by decide) ⟨41,-34⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-135734949,101447252⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-231,223⟩,⟨-229,-590⟩,⟨-177,-212⟩⟩ ⟨⟨-44,-1132⟩,⟨-319,-234⟩,⟨-883,-711⟩⟩ ⟨⟨488,420⟩,⟨768,-648⟩,⟨-1090,1378⟩⟩ ⟨-239,319⟩ ⟨-187,964⟩ ⟨683,-576⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-821576975,-1009429136⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨75,7⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨75,7⟩) ⟨75,7⟩ ⟨2167228500,1088144932⟩ := by
  apply noExit φ S _ _ _ vs0 [0, 7, 14, 16, 23, 26, 33, 35, 42, 49, 77, 79, 81, 84, 86, 88, 90, 93, 95, 97] inject0 pre0 loc0
  intro i hi
  simp at hi
  rcases hi with hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi|hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
  · obtain rfl : i = ⟨7,by decide⟩ := Fin.ext hi
    exact cut7
  · obtain rfl : i = ⟨14,by decide⟩ := Fin.ext hi
    exact cut14
  · obtain rfl : i = ⟨16,by decide⟩ := Fin.ext hi
    exact cut16
  · obtain rfl : i = ⟨23,by decide⟩ := Fin.ext hi
    exact cut23
  · obtain rfl : i = ⟨26,by decide⟩ := Fin.ext hi
    exact cut26
  · obtain rfl : i = ⟨33,by decide⟩ := Fin.ext hi
    exact cut33
  · obtain rfl : i = ⟨35,by decide⟩ := Fin.ext hi
    exact cut35
  · obtain rfl : i = ⟨42,by decide⟩ := Fin.ext hi
    exact cut42
  · obtain rfl : i = ⟨49,by decide⟩ := Fin.ext hi
    exact cut49
  · obtain rfl : i = ⟨77,by decide⟩ := Fin.ext hi
    exact cut77
  · obtain rfl : i = ⟨79,by decide⟩ := Fin.ext hi
    exact cut79
  · obtain rfl : i = ⟨81,by decide⟩ := Fin.ext hi
    exact cut81
  · obtain rfl : i = ⟨84,by decide⟩ := Fin.ext hi
    exact cut84
  · obtain rfl : i = ⟨86,by decide⟩ := Fin.ext hi
    exact cut86
  · obtain rfl : i = ⟨88,by decide⟩ := Fin.ext hi
    exact cut88
  · obtain rfl : i = ⟨90,by decide⟩ := Fin.ext hi
    exact cut90
  · obtain rfl : i = ⟨93,by decide⟩ := Fin.ext hi
    exact cut93
  · obtain rfl : i = ⟨95,by decide⟩ := Fin.ext hi
    exact cut95
  · obtain rfl : i = ⟨97,by decide⟩ := Fin.ext hi
    exact cut97
end F149
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done149 (clh : Squarefree ((⟨1,0⟩:G)*⟨75,7⟩) → Short ⟨1,0⟩ ⟨75,7⟩) : ¬ bad ⟨75,7⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨75,7⟩:G) := (sfTwo ⟨1,-1⟩ ⟨34,41⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨75,7⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨75,7⟩) _ ⟨1,0⟩ ⟨0,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F149.deny0 φ S
  · right;left;unfold multiple;decide
namespace F150
def vs0 : List (Rep ⟨1,0⟩ ⟨71,27⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-867,-4246⟩,⟨65,40⟩,⟨82,533⟩⟩,⟨-121,46⟩,⟨⟨-867,-4246⟩,⟨65,40⟩,⟨82,533⟩⟩,⟨-7,-66⟩⟩,⟨⟨⟨-973,-90⟩,⟨53,25⟩,⟨-6,-171⟩⟩,⟨50,-11⟩,⟨⟨-973,-90⟩,⟨53,25⟩,⟨-6,-171⟩⟩,⟨-15,-13⟩⟩,⟨⟨⟨1316,-1531⟩,⟨-127,-5⟩,⟨402,507⟩⟩,⟨-47,-72⟩,⟨⟨1316,-1531⟩,⟨-127,-5⟩,⟨402,507⟩⟩,⟨-10,71⟩⟩,⟨⟨⟨1560,-16001⟩,⟨-868,-310⟩,⟨-1950,563⟩⟩,⟨337,160⟩,⟨⟨1560,-16001⟩,⟨-868,-310⟩,⟨-1950,563⟩⟩,⟨165,19⟩⟩,⟨⟨⟨8293,948⟩,⟨-178,429⟩,⟨-1003,-1698⟩⟩,⟨-11,0⟩,⟨⟨8293,948⟩,⟨-178,429⟩,⟨-1003,-1698⟩⟩,⟨-7,-5⟩⟩,⟨⟨⟨-2115,3414⟩,⟨221,-55⟩,⟨-536,-754⟩⟩,⟨-47,-18⟩,⟨⟨-2115,3414⟩,⟨221,-55⟩,⟨-536,-754⟩⟩,⟨11,38⟩⟩,⟨⟨⟨106,-1⟩,⟨-1,4⟩,⟨-8,-21⟩⟩,⟨8,3⟩,⟨⟨106,-1⟩,⟨-1,4⟩,⟨-8,-21⟩⟩,⟨-2,-6⟩⟩,⟨⟨⟨20365,29112⟩,⟨1454,1389⟩,⟨5794,6589⟩⟩,⟨85,-28⟩,⟨⟨20365,29112⟩,⟨1454,1389⟩,⟨5794,6589⟩⟩,⟨-42,-33⟩⟩,⟨⟨⟨957,3356⟩,⟨128,-290⟩,⟨-1161,-480⟩⟩,⟨-40,87⟩,⟨⟨957,3356⟩,⟨128,-290⟩,⟨-1161,-480⟩⟩,⟨40,-18⟩⟩,⟨⟨⟨-1482,2085⟩,⟨-356,282⟩,⟨1940,-1478⟩⟩,⟨58,-133⟩,⟨⟨-1482,2085⟩,⟨-356,282⟩,⟨1940,-1478⟩⟩,⟨1,-46⟩⟩,⟨⟨⟨-2099,1026⟩,⟨132,59⟩,⟨-49,-594⟩⟩,⟨43,-28⟩,⟨⟨-2099,1026⟩,⟨132,59⟩,⟨-49,-594⟩⟩,⟨3,-22⟩⟩,⟨⟨⟨79,-4660⟩,⟨-190,176⟩,⟨1003,444⟩⟩,⟨-2,-17⟩,⟨⟨79,-4660⟩,⟨-190,176⟩,⟨1003,444⟩⟩,⟨-2,1⟩⟩,⟨⟨⟨-4847,-488⟩,⟨101,-253⟩,⟨598,983⟩⟩,⟨-8,-17⟩,⟨⟨-4847,-488⟩,⟨101,-253⟩,⟨598,983⟩⟩,⟨-5,-2⟩⟩,⟨⟨⟨2426,8033⟩,⟨230,396⟩,⟨801,1782⟩⟩,⟨41,-34⟩,⟨⟨2426,8033⟩,⟨230,396⟩,⟨801,1782⟩⟩,⟨-21,-6⟩⟩,⟨⟨⟨238,-1783⟩,⟨-126,-44⟩,⟨503,673⟩⟩,⟨22,-37⟩,⟨⟨238,-1783⟩,⟨-126,-44⟩,⟨503,673⟩⟩,⟨-19,-5⟩⟩,⟨⟨⟨878,4097⟩,⟨64,192⟩,⟨337,754⟩⟩,⟨55,4⟩,⟨⟨878,4097⟩,⟨64,192⟩,⟨337,754⟩⟩,⟨0,-8⟩⟩,⟨⟨⟨5140,1249⟩,⟨82,135⟩,⟨379,-485⟩⟩,⟨-98,-15⟩,⟨⟨5140,1249⟩,⟨82,135⟩,⟨379,-485⟩⟩,⟨-27,42⟩⟩,⟨⟨⟨-6154,-6205⟩,⟨-697,-425⟩,⟨-1468,-2568⟩⟩,⟨170,-27⟩,⟨⟨-6154,-6205⟩,⟨-697,-425⟩,⟨-1468,-2568⟩⟩,⟨-20,-49⟩⟩,⟨⟨⟨5972,2665⟩,⟨357,65⟩,⟨1466,451⟩⟩,⟨15,-26⟩,⟨⟨5972,2665⟩,⟨357,65⟩,⟨1466,451⟩⟩,⟨-5,-7⟩⟩,⟨⟨⟨1197,-7358⟩,⟨-252,-381⟩,⟨-373,-933⟩⟩,⟨41,-50⟩,⟨⟨1197,-7358⟩,⟨-252,-381⟩,⟨-373,-933⟩⟩,⟨44,12⟩⟩,⟨⟨⟨723,-2620⟩,⟨130,96⟩,⟨-661,269⟩⟩,⟨-25,-24⟩,⟨⟨723,-2620⟩,⟨130,96⟩,⟨-661,269⟩⟩,⟨7,-1⟩⟩,⟨⟨⟨-2217,-1730⟩,⟨127,-92⟩,⟨-12,664⟩⟩,⟨-1,4⟩,⟨⟨-2217,-1730⟩,⟨127,-92⟩,⟨-12,664⟩⟩,⟨-2,0⟩⟩,⟨⟨⟨-35900,23599⟩,⟨-1012,-1461⟩,⟨6885,3650⟩⟩,⟨330,241⟩,⟨⟨-35900,23599⟩,⟨-1012,-1461⟩,⟨6885,3650⟩⟩,⟨165,45⟩⟩,⟨⟨⟨-11966,-11165⟩,⟨591,-499⟩,⟨-1078,2990⟩⟩,⟨-86,-215⟩,⟨⟨-11966,-11165⟩,⟨591,-499⟩,⟨-1078,2990⟩⟩,⟨-68,-2⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨71,27⟩) ⟨71,27⟩ ⟨-616280284,2452705812⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,9,3⟩ : Place 41) (⟨10,76,51⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨71,27⟩ ⟨-616280284,2452705812⟩ (picked vs0 i).w && test right ⟨71,27⟩ ⟨-616280284,2452705812⟩ (picked vs0 i).w) = true → i.val ∈ [0] := by decide +kernel
def vs1 : List (Rep ⟨1,0⟩ ⟨71,27⟩) := [⟨⟨⟨6493,-33572⟩,⟨1694,770⟩,⟨-7263,3948⟩⟩,⟨-84,99⟩,⟨⟨-1,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-36,-5⟩⟩,⟨⟨⟨-3976,13675⟩,⟨-1046,-1213⟩,⟨5595,-3960⟩⟩,⟨-36,75⟩,⟨⟨1,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨-63,5⟩⟩,⟨⟨⟨-18864,11373⟩,⟨-874,839⟩,⟨-4045,3128⟩⟩,⟨-78,63⟩,⟨⟨0,0⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨24,1⟩⟩,⟨⟨⟨-26690,29007⟩,⟨2005,2177⟩,⟨1838,-2227⟩⟩,⟨399,330⟩,⟨⟨-1,0⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨119,-84⟩⟩,⟨⟨⟨32278,-37871⟩,⟨357,3186⟩,⟨-5492,-4007⟩⟩,⟨-474,-45⟩,⟨⟨-1,-1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-228,-131⟩⟩,⟨⟨⟨2789,-1398⟩,⟨128,97⟩,⟨-746,412⟩⟩,⟨-111,-96⟩,⟨⟨1,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨53,-6⟩⟩,⟨⟨⟨51159,-15480⟩,⟨6649,-233⟩,⟨20740,8158⟩⟩,⟨-957,288⟩,⟨⟨0,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-165,46⟩⟩,⟨⟨⟨-9112,23345⟩,⟨1300,-554⟩,⟨-4278,-4068⟩⟩,⟨12,-45⟩,⟨⟨1,1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨9,22⟩⟩,⟨⟨⟨-17421,1452⟩,⟨721,562⟩,⟨1294,-3572⟩⟩,⟨69,-36⟩,⟨⟨0,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨18,-11⟩⟩,⟨⟨⟨28286,43675⟩,⟨-328,-4396⟩,⟨-8069,9321⟩⟩,⟨-210,453⟩,⟨⟨1,-1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨77,-21⟩⟩,⟨⟨⟨-73422,-87453⟩,⟨5806,-2220⟩,⟨-4964,27912⟩⟩,⟨402,393⟩,⟨⟨0,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨31,438⟩⟩,⟨⟨⟨-11807,86408⟩,⟨3790,-3024⟩,⟨-17179,-9817⟩⟩,⟨-75,12⟩,⟨⟨-1,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-31,6⟩⟩,⟨⟨⟨-222091,-173336⟩,⟨11004,-9465⟩,⟨3998,66532⟩⟩,⟨-639,-534⟩,⟨⟨1,-1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨54,569⟩⟩,⟨⟨⟨16722,-243⟩,⟨-278,49⟩,⟨1615,1222⟩⟩,⟨132,-333⟩,⟨⟨0,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨150,-86⟩⟩,⟨⟨⟨-76135,20072⟩,⟨-904,-4964⟩,⟨15526,5781⟩⟩,⟨354,375⟩,⟨⟨1,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-37,-144⟩⟩,⟨⟨⟨21271,-2394⟩,⟨-84,-536⟩,⟨2491,-5087⟩⟩,⟨387,30⟩,⟨⟨-1,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-36,182⟩⟩,⟨⟨⟨-4498,-27⟩,⟨192,139⟩,⟨323,-821⟩⟩,⟨-48,45⟩,⟨⟨1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨30,-17⟩⟩,⟨⟨⟨68632,-3819⟩,⟨4485,487⟩,⟨22570,-710⟩⟩,⟨-576,75⟩,⟨⟨-1,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-147,-109⟩⟩,⟨⟨⟨6701,7844⟩,⟨-405,182⟩,⟨-253,-965⟩⟩,⟨-75,-228⟩,⟨⟨1,1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨-92,-6⟩⟩,⟨⟨⟨6561,7158⟩,⟨-3,-421⟩,⟨-1533,920⟩⟩,⟨-60,159⟩,⟨⟨0,0⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-145,72⟩⟩,⟨⟨⟨43736,44371⟩,⟨2290,1956⟩,⟨10059,9730⟩⟩,⟨57,450⟩,⟨⟨1,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-117,49⟩⟩,⟨⟨⟨19263,-18686⟩,⟨314,432⟩,⟨8315,2038⟩⟩,⟨372,207⟩,⟨⟨0,-1⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨27,196⟩⟩,⟨⟨⟨-26214,-68521⟩,⟨-2309,-2971⟩,⟨-6560,-14072⟩⟩,⟨78,-327⟩,⟨⟨0,1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨7,147⟩⟩,⟨⟨⟨-13718,14517⟩,⟨1383,405⟩,⟨28,-4023⟩⟩,⟨-141,-204⟩,⟨⟨-1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨97,111⟩⟩,⟨⟨⟨-29078,-20147⟩,⟨281,433⟩,⟨195,-4360⟩⟩,⟨69,-516⟩,⟨⟨-1,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-41,-180⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨1,0⟩ ⟨71,27⟩ ⟨2,0⟩ ⟨-616280284,2452705812⟩) ⟨71,27⟩ ⟨-616280284,2452705812⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨9,9,3⟩ : Place 41) (⟨10,76,51⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨71,27⟩ ⟨-616280284,2452705812⟩ (picked vs1 i).w && test right ⟨71,27⟩ ⟨-616280284,2452705812⟩ (picked vs1 i).w) = true → i.val ∈ [8] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨71,27⟩ ⟨-616280284,2452705812⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨2452705812,616280284⟩ ⟨857826268,737053276⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^5*(⟨24,1⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^4*(⟨24,1⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,-1⟩) (q:=⟨2,1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (otherFive _ _) 4) (cpCert ⟨2,-4⟩ (by decide))) (loses (oddOk (p:=577) (n:=7) (j:=2457177335992796391936) (m:=(⟨24,1⟩:G)^5) (by decide) (by decide) (by decide) ⟨24,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨2483884,-1163918⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (scalarRule _ _ (by decide))
  case hb => exact cpCert ⟨1,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut33 : Reject ⟨71,27⟩ ⟨-616280284,2452705812⟩ (3*(picked vs1 ⟨8,by decide⟩).t) (picked vs1 ⟨8,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨2452705812,616280284⟩ ⟨857826268,737053276⟩ ⟨1,0⟩ _ ⟨⟨-101785997,-757972886⟩,⟨-446975339,720034236⟩,⟨1354609017,-582346329⟩⟩ 220319
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^5*(⟨24,1⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^4*(⟨24,1⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,-1⟩) (q:=⟨2,1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (otherFive _ _) 4) (cpCert ⟨2,-4⟩ (by decide))) (loses (oddOk (p:=577) (n:=7) (j:=2457177335992796391936) (m:=(⟨24,1⟩:G)^5) (by decide) (by decide) (by decide) ⟨24,1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨2483884,-1163918⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-19,138⟩,⟨348,-55⟩,⟨185,-172⟩⟩ ⟨⟨551,-721⟩,⟨-32,-352⟩,⟨998,139⟩⟩ ⟨⟨-593,1455⟩,⟨-542,-690⟩,⟨452,367⟩⟩ ⟨57,-125⟩ ⟨389,-1037⟩ ⟨2091,-1268⟩ (by decide +kernel))
  case hb => exact cpCert ⟨598425841,-292196912⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨71,27⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨71,27⟩) ⟨71,27⟩ ⟨-616280284,2452705812⟩ := by
  apply noExit φ S _ _ _ vs0 [0] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨71,27⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨1,0⟩ ⟨71,27⟩ ⟨2,0⟩ ⟨-616280284,2452705812⟩) ⟨71,27⟩ ⟨-616280284,2452705812⟩ := by
  apply noExit φ S _ _ _ vs1 [8] inject1 pre1 loc1
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨8,by decide⟩ := Fin.ext hi
    exact cut33
end F150
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done150 (clh : Squarefree ((⟨1,0⟩:G)*⟨71,27⟩) → Short ⟨1,0⟩ ⟨71,27⟩) : ¬ bad ⟨71,27⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨71,27⟩:G) := (sfTwo ⟨1,-1⟩ ⟨22,49⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,-1⟩ ⟨-1,24⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨71,27⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨71,27⟩) _ ⟨1,0⟩ ⟨2,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F150.deny0 φ S
  · right; right; exact F150.deny1 φ S
namespace F151
def vs0 : List (Rep ⟨1,0⟩ ⟨73,21⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨12486,5855⟩,⟨661,-438⟩,⟨472,-277⟩⟩,⟨40,223⟩,⟨⟨12486,5855⟩,⟨661,-438⟩,⟨472,-277⟩⟩,⟨107,-25⟩⟩,⟨⟨⟨288,-225⟩,⟨-20,-4⟩,⟨20,84⟩⟩,⟨0,1⟩,⟨⟨288,-225⟩,⟨-20,-4⟩,⟨20,84⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-224,31⟩,⟨-12,4⟩,⟨-52,12⟩⟩,⟨0,1⟩,⟨⟨-224,31⟩,⟨-12,4⟩,⟨-52,12⟩⟩,⟨0,0⟩⟩,⟨⟨⟨14092,-18393⟩,⟨-1147,163⟩,⟨3248,4392⟩⟩,⟨64,181⟩,⟨⟨14092,-18393⟩,⟨-1147,163⟩,⟨3248,4392⟩⟩,⟨-14,8⟩⟩,⟨⟨⟨0,-57⟩,⟨3,1⟩,⟨-11,8⟩⟩,⟨1,0⟩,⟨⟨0,-57⟩,⟨3,1⟩,⟨-11,8⟩⟩,⟨0,0⟩⟩,⟨⟨⟨585,-384⟩,⟨31,-13⟩,⟨80,-67⟩⟩,⟨0,-1⟩,⟨⟨585,-384⟩,⟨31,-13⟩,⟨80,-67⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-543,240⟩,⟨31,11⟩,⟨-4,-127⟩⟩,⟨0,-1⟩,⟨⟨-543,240⟩,⟨31,11⟩,⟨-4,-127⟩⟩,⟨0,0⟩⟩,⟨⟨⟨79,-48⟩,⟨1,5⟩,⟨-20,-9⟩⟩,⟨0,1⟩,⟨⟨79,-48⟩,⟨1,5⟩,⟨-20,-9⟩⟩,⟨0,0⟩⟩,⟨⟨⟨2503,3662⟩,⟨-199,56⟩,⟨330,-783⟩⟩,⟨-93,8⟩,⟨⟨2503,3662⟩,⟨-199,56⟩,⟨330,-783⟩⟩,⟨33,24⟩⟩,⟨⟨⟨-9781,176⟩,⟨171,-518⟩,⟨1370,1860⟩⟩,⟨1,0⟩,⟨⟨-9781,176⟩,⟨171,-518⟩,⟨1370,1860⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-4540,10899⟩,⟨610,45⟩,⟨-1882,-2292⟩⟩,⟨164,159⟩,⟨⟨-4540,10899⟩,⟨610,45⟩,⟨-1882,-2292⟩⟩,⟨30,-31⟩⟩,⟨⟨⟨-647,984⟩,⟨-18,31⟩,⟨-153,197⟩⟩,⟨19,-54⟩,⟨⟨-647,984⟩,⟨-18,31⟩,⟨-153,197⟩⟩,⟨-19,7⟩⟩,⟨⟨⟨438,-191⟩,⟨14,-11⟩,⟨93,-17⟩⟩,⟨-10,3⟩,⟨⟨438,-191⟩,⟨14,-11⟩,⟨93,-17⟩⟩,⟨0,2⟩⟩,⟨⟨⟨3155,2472⟩,⟨-240,83⟩,⟨435,-611⟩⟩,⟨-91,-90⟩,⟨⟨3155,2472⟩,⟨-240,83⟩,⟨435,-611⟩⟩,⟨28,37⟩⟩,⟨⟨⟨-1005,1458⟩,⟨264,183⟩,⟨861,-458⟩⟩,⟨-21,26⟩,⟨⟨-1005,1458⟩,⟨264,183⟩,⟨861,-458⟩⟩,⟨3,-1⟩⟩,⟨⟨⟨768,-621⟩,⟨39,-42⟩,⟨173,-150⟩⟩,⟨-10,3⟩,⟨⟨768,-621⟩,⟨39,-42⟩,⟨173,-150⟩⟩,⟨-3,0⟩⟩,⟨⟨⟨147,42⟩,⟨-1,-10⟩,⟨-25,13⟩⟩,⟨1,0⟩,⟨⟨147,42⟩,⟨-1,-10⟩,⟨-25,13⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-61,-128⟩,⟨-2,9⟩,⟨30,-9⟩⟩,⟨-3,-10⟩,⟨⟨-61,-128⟩,⟨-2,9⟩,⟨30,-9⟩⟩,⟨2,6⟩⟩,⟨⟨⟨-11933,14432⟩,⟨593,-42⟩,⟨-3102,-2478⟩⟩,⟨39,46⟩,⟨⟨-11933,14432⟩,⟨593,-42⟩,⟨-3102,-2478⟩⟩,⟨-7,-48⟩⟩,⟨⟨⟨17,-88⟩,⟨0,-5⟩,⟨2,-21⟩⟩,⟨1,0⟩,⟨⟨17,-88⟩,⟨0,-5⟩,⟨2,-21⟩⟩,⟨0,0⟩⟩,⟨⟨⟨822,-767⟩,⟨81,-43⟩,⟨380,-208⟩⟩,⟨-62,47⟩,⟨⟨822,-767⟩,⟨81,-43⟩,⟨380,-208⟩⟩,⟨-13,5⟩⟩,⟨⟨⟨-152,177⟩,⟨13,0⟩,⟨-23,-50⟩⟩,⟨0,-1⟩,⟨⟨-152,177⟩,⟨13,0⟩,⟨-23,-50⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1367,-3670⟩,⟨200,8⟩,⟨-438,720⟩⟩,⟨-3,-10⟩,⟨⟨-1367,-3670⟩,⟨200,8⟩,⟨-438,720⟩⟩,⟨4,1⟩⟩,⟨⟨⟨-907,2542⟩,⟨85,29⟩,⟨-133,-639⟩⟩,⟨95,-36⟩,⟨⟨-907,2542⟩,⟨85,29⟩,⟨-133,-639⟩⟩,⟨14,51⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨73,21⟩) ⟨73,21⟩ ⟨428492188,2492380716⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,18,10⟩ : Place 41) (⟨32,2,24⟩ : Place 41) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨73,21⟩ ⟨428492188,2492380716⟩ (picked vs0 i).w && test right ⟨73,21⟩ ⟨428492188,2492380716⟩ (picked vs0 i).w) = true → i.val ∈ [0] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨73,21⟩ ⟨428492188,2492380716⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨2492380716,-428492188⟩ ⟨1082650724,327079268⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^5*(⟨24,-1⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^4*(⟨24,-1⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,-1⟩) (q:=⟨2,1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (otherFive _ _) 4) (cpCert ⟨2,-4⟩ (by decide))) (loses (oddOk (p:=577) (n:=7) (j:=2457177335992796391936) (m:=(⟨24,-1⟩:G)^5) (by decide) (by decide) (by decide) ⟨24,-1⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨1804539,1058964⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (scalarRule _ _ (by decide))
  case hb => exact cpCert ⟨1,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨73,21⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨73,21⟩) ⟨73,21⟩ ⟨428492188,2492380716⟩ := by
  apply noExit φ S _ _ _ vs0 [0] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
end F151
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done151 (clh : Squarefree ((⟨1,0⟩:G)*⟨73,21⟩) → Short ⟨1,0⟩ ⟨73,21⟩) : ¬ bad ⟨73,21⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨73,21⟩:G) := (sfTwo ⟨1,-1⟩ ⟨26,47⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,-1⟩ ⟨1,24⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨73,21⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨73,21⟩) _ ⟨1,0⟩ ⟨1,0⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F151.deny0 φ S
  · right;left;unfold multiple;decide
namespace F152
def vs0 : List (Rep ⟨1,0⟩ ⟨65,41⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨7856,6923⟩,⟨-495,404⟩,⟨-169,-2628⟩⟩,⟨26,-5⟩,⟨⟨7856,6923⟩,⟨-495,404⟩,⟨-169,-2628⟩⟩,⟨4,-6⟩⟩,⟨⟨⟨3779,88⟩,⟨99,-250⟩,⟨33,-326⟩⟩,⟨-37,30⟩,⟨⟨3779,88⟩,⟨99,-250⟩,⟨33,-326⟩⟩,⟨16,-1⟩⟩,⟨⟨⟨-1408,3021⟩,⟨-1,-111⟩,⟨625,232⟩⟩,⟨-123,-50⟩,⟨⟨-1408,3021⟩,⟨-1,-111⟩,⟨625,232⟩⟩,⟨-43,74⟩⟩,⟨⟨⟨-2076,-51103⟩,⟨-1357,-2836⟩,⟨-4417,-13733⟩⟩,⟨434,41⟩,⟨⟨-2076,-51103⟩,⟨-1357,-2836⟩,⟨-4417,-13733⟩⟩,⟨-127,-196⟩⟩,⟨⟨⟨-2945,80434⟩,⟨5034,-2189⟩,⟨28125,22476⟩⟩,⟨-963,-448⟩,⟨⟨-2945,80434⟩,⟨5034,-2189⟩,⟨28125,22476⟩⟩,⟨333,383⟩⟩,⟨⟨⟨-32751,-27800⟩,⟨486,2319⟩,⟨8618,-5193⟩⟩,⟨-77,-102⟩,⟨⟨-32751,-27800⟩,⟨486,2319⟩,⟨8618,-5193⟩⟩,⟨-24,41⟩⟩,⟨⟨⟨5178,3595⟩,⟨-89,-345⟩,⟨-1256,908⟩⟩,⟨6,5⟩,⟨⟨5178,3595⟩,⟨-89,-345⟩,⟨-1256,908⟩⟩,⟨1,0⟩⟩,⟨⟨⟨774,-139⟩,⟨12,-108⟩,⟨453,-282⟩⟩,⟨-27,-62⟩,⟨⟨774,-139⟩,⟨12,-108⟩,⟨453,-282⟩⟩,⟨2,5⟩⟩,⟨⟨⟨-129,68⟩,⟨0,-8⟩,⟨25,8⟩⟩,⟨-8,13⟩,⟨⟨-129,68⟩,⟨0,-8⟩,⟨25,8⟩⟩,⟨-3,2⟩⟩,⟨⟨⟨-40657,-17238⟩,⟨-2492,-90⟩,⟨-10113,-2438⟩⟩,⟨-2,57⟩,⟨⟨-40657,-17238⟩,⟨-2492,-90⟩,⟨-10113,-2438⟩⟩,⟨-9,-9⟩⟩,⟨⟨⟨-7362,31897⟩,⟨-1350,-610⟩,⟨2801,-3224⟩⟩,⟨-361,-256⟩,⟨⟨-7362,31897⟩,⟨-1350,-610⟩,⟨2801,-3224⟩⟩,⟨-142,-136⟩⟩,⟨⟨⟨7392,9479⟩,⟨-704,-608⟩,⟨4132,-4584⟩⟩,⟨32,73⟩,⟨⟨7392,9479⟩,⟨-704,-608⟩,⟨4132,-4584⟩⟩,⟨17,19⟩⟩,⟨⟨⟨-375,-28⟩,⟨5,-21⟩,⟨46,67⟩⟩,⟨14,-11⟩,⟨⟨-375,-28⟩,⟨5,-21⟩,⟨46,67⟩⟩,⟨1,6⟩⟩,⟨⟨⟨-5168,-3031⟩,⟨215,-250⟩,⟨231,1425⟩⟩,⟨-8,-5⟩,⟨⟨-5168,-3031⟩,⟨215,-250⟩,⟨231,1425⟩⟩,⟨4,0⟩⟩,⟨⟨⟨110127,-27558⟩,⟨-1111,-8035⟩,⟨3338,-5629⟩⟩,⟨690,-959⟩,⟨⟨110127,-27558⟩,⟨-1111,-8035⟩,⟨3338,-5629⟩⟩,⟨-433,-394⟩⟩,⟨⟨⟨48737,18020⟩,⟨-1267,-5552⟩,⟨-22487,20461⟩⟩,⟨-1007,268⟩,⟨⟨48737,18020⟩,⟨-1267,-5552⟩,⟨-22487,20461⟩⟩,⟨-210,-206⟩⟩,⟨⟨⟨-14799,-14642⟩,⟨-993,-358⟩,⟨-4341,-2344⟩⟩,⟨37,-100⟩,⟨⟨-14799,-14642⟩,⟨-993,-358⟩,⟨-4341,-2344⟩⟩,⟨26,-33⟩⟩,⟨⟨⟨2524,223⟩,⟨-101,-97⟩,⟨-247,540⟩⟩,⟨-9,14⟩,⟨⟨2524,223⟩,⟨-101,-97⟩,⟨-247,540⟩⟩,⟨4,1⟩⟩,⟨⟨⟨11001,-18360⟩,⟨199,-1209⟩,⟨2029,-5048⟩⟩,⟨122,127⟩,⟨⟨11001,-18360⟩,⟨199,-1209⟩,⟨2029,-5048⟩⟩,⟨-61,21⟩⟩,⟨⟨⟨1493,342⟩,⟨-71,-67⟩,⟨-164,324⟩⟩,⟨-35,38⟩,⟨⟨1493,342⟩,⟨-71,-67⟩,⟨-164,324⟩⟩,⟨-12,11⟩⟩,⟨⟨⟨-3686,-971⟩,⟨-63,490⟩,⟨249,-1574⟩⟩,⟨-178,-177⟩,⟨⟨-3686,-971⟩,⟨-63,490⟩,⟨249,-1574⟩⟩,⟨-14,20⟩⟩,⟨⟨⟨-4016,2709⟩,⟨264,31⟩,⟨-205,-1040⟩⟩,⟨-60,41⟩,⟨⟨-4016,2709⟩,⟨264,31⟩,⟨-205,-1040⟩⟩,⟨-6,-25⟩⟩,⟨⟨⟨-2306,-6431⟩,⟨-118,375⟩,⟨1597,-92⟩⟩,⟨50,21⟩,⟨⟨-2306,-6431⟩,⟨-118,375⟩,⟨1597,-92⟩⟩,⟨-31,-8⟩⟩,⟨⟨⟨-697,840⟩,⟨-18,61⟩,⟨-135,219⟩⟩,⟨1,-30⟩,⟨⟨-697,840⟩,⟨-18,61⟩,⟨-135,219⟩⟩,⟨-1,-18⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨65,41⟩) ⟨65,41⟩ ⟨-2537783300,863322076⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨32,5,13⟩ : Place 41) (⟨10,19,25⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨65,41⟩ ⟨-2537783300,863322076⟩ (picked vs0 i).w && test right ⟨65,41⟩ ⟨-2537783300,863322076⟩ (picked vs0 i).w) = true → i.val ∈ [6] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut6 : Reject ⟨65,41⟩ ⟨-2537783300,863322076⟩ (3*(picked vs0 ⟨6,by decide⟩).t) (picked vs0 ⟨6,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨863322076,2537783300⟩ ⟨863322076,2537783300⟩ ⟨1,0⟩ _ ⟨⟨-1086876994,-382752203⟩,⟨96391150,-1252454466⟩,⟨-1350442350,63507631⟩⟩ 205279
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨53,-12⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨53,-12⟩:G)^5) (by decide) (by decide) (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (loses (oddOk (p:=2953) (n:=7) (j:=1156478521668369307060709952) (m:=(⟨53,-12⟩:G)^5) (by decide) (by decide) (by decide) ⟨53,-12⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨79305728,-26978815⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-4,-628⟩,⟨476,-723⟩,⟨210,-158⟩⟩ ⟨⟨-231,-726⟩,⟨252,-83⟩,⟨-869,1016⟩⟩ ⟨⟨904,-131⟩,⟨-608,-712⟩,⟨780,909⟩⟩ ⟨-78,513⟩ ⟨-188,-459⟩ ⟨-615,1010⟩ (by decide +kernel))
  case hb => exact cpCert ⟨574673113,-242228408⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨65,41⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨65,41⟩) ⟨65,41⟩ ⟨-2537783300,863322076⟩ := by
  apply noExit φ S _ _ _ vs0 [6] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨6,by decide⟩ := Fin.ext hi
    exact cut6
end F152
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done152 (clh : Squarefree ((⟨1,0⟩:G)*⟨65,41⟩) → Short ⟨1,0⟩ ⟨65,41⟩) : ¬ bad ⟨65,41⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨65,41⟩:G) := (sfTwo ⟨1,-1⟩ ⟨12,53⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide)))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨65,41⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨65,41⟩) _ ⟨1,0⟩ ⟨2,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F152.deny0 φ S
  · right;left;unfold multiple;decide
namespace F153
def vs0 : List (Rep ⟨1,0⟩ ⟨61,47⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨9899,16442⟩,⟨163,-1048⟩,⟨-4095,480⟩⟩,⟨-181,64⟩,⟨⟨9899,16442⟩,⟨163,-1048⟩,⟨-4095,480⟩⟩,⟨-22,13⟩⟩,⟨⟨⟨962,2333⟩,⟨-183,-199⟩,⟨1081,-1213⟩⟩,⟨-48,145⟩,⟨⟨962,2333⟩,⟨-183,-199⟩,⟨1081,-1213⟩⟩,⟨19,-20⟩⟩,⟨⟨⟨-24,181⟩,⟨-2,-61⟩,⟨-227,-149⟩⟩,⟨-26,-31⟩,⟨⟨-24,181⟩,⟨-2,-61⟩,⟨-227,-149⟩⟩,⟨-7,15⟩⟩,⟨⟨⟨-53182,16183⟩,⟨-2064,1854⟩,⟨-10197,6931⟩⟩,⟨-82,233⟩,⟨⟨-53182,16183⟩,⟨-2064,1854⟩,⟨-10197,6931⟩⟩,⟨202,-74⟩⟩,⟨⟨⟨-22891,-36830⟩,⟨872,1085⟩,⟨6074,5188⟩⟩,⟨505,-328⟩,⟨⟨-22891,-36830⟩,⟨872,1085⟩,⟨6074,5188⟩⟩,⟨87,129⟩⟩,⟨⟨⟨1538,-1883⟩,⟨131,14⟩,⟨-788,309⟩⟩,⟨-70,-21⟩,⟨⟨1538,-1883⟩,⟨131,14⟩,⟨-788,309⟩⟩,⟨-24,12⟩⟩,⟨⟨⟨7433,21138⟩,⟨905,-348⟩,⟨-969,822⟩⟩,⟨49,-140⟩,⟨⟨7433,21138⟩,⟨905,-348⟩,⟨-969,822⟩⟩,⟨53,52⟩⟩,⟨⟨⟨2716,-1095⟩,⟨41,132⟩,⟨-603,-246⟩⟩,⟨-58,-23⟩,⟨⟨2716,-1095⟩,⟨41,132⟩,⟨-603,-246⟩⟩,⟨-10,28⟩⟩,⟨⟨⟨-838,277⟩,⟨54,45⟩,⟨97,-91⟩⟩,⟨-58,7⟩,⟨⟨-838,277⟩,⟨54,45⟩,⟨97,-91⟩⟩,⟨-19,-14⟩⟩,⟨⟨⟨3925,576⟩,⟨-55,-149⟩,⟨-76,558⟩⟩,⟨-35,84⟩,⟨⟨3925,576⟩,⟨-55,-149⟩,⟨-76,558⟩⟩,⟨-50,-11⟩⟩,⟨⟨⟨-83,626⟩,⟨-24,27⟩,⟨-106,238⟩⟩,⟨-5,2⟩,⟨⟨-83,626⟩,⟨-24,27⟩,⟨-106,238⟩⟩,⟨1,-1⟩⟩,⟨⟨⟨-1409,2486⟩,⟨145,31⟩,⟨-384,-908⟩⟩,⟨23,-58⟩,⟨⟨-1409,2486⟩,⟨145,31⟩,⟨-384,-908⟩⟩,⟨0,-14⟩⟩,⟨⟨⟨550,-2007⟩,⟨-59,76⟩,⟨507,154⟩⟩,⟨10,-57⟩,⟨⟨550,-2007⟩,⟨-59,76⟩,⟨507,154⟩⟩,⟨3,-7⟩⟩,⟨⟨⟨268,-1617⟩,⟨355,-51⟩,⟨-1467,261⟩⟩,⟨-94,59⟩,⟨⟨268,-1617⟩,⟨355,-51⟩,⟨-1467,261⟩⟩,⟨-33,23⟩⟩,⟨⟨⟨-1624,-517⟩,⟨90,-56⟩,⟨88,91⟩⟩,⟨-69,56⟩,⟨⟨-1624,-517⟩,⟨90,-56⟩,⟨88,91⟩⟩,⟨37,37⟩⟩,⟨⟨⟨3737,-25792⟩,⟨-1308,-429⟩,⟨-58,-586⟩⟩,⟨-157,12⟩,⟨⟨3737,-25792⟩,⟨-1308,-429⟩,⟨-58,-586⟩⟩,⟨42,-10⟩⟩,⟨⟨⟨1973,-390⟩,⟨105,-77⟩,⟨442,-271⟩⟩,⟨20,-9⟩,⟨⟨1973,-390⟩,⟨105,-77⟩,⟨442,-271⟩⟩,⟨-6,9⟩⟩,⟨⟨⟨120,-1761⟩,⟨105,-31⟩,⟨-407,481⟩⟩,⟨-50,-49⟩,⟨⟨120,-1761⟩,⟨105,-31⟩,⟨-407,481⟩⟩,⟨-8,34⟩⟩,⟨⟨⟨12474,-11981⟩,⟨594,643⟩,⟨-4254,-233⟩⟩,⟨-114,151⟩,⟨⟨12474,-11981⟩,⟨594,643⟩,⟨-4254,-233⟩⟩,⟨86,-20⟩⟩,⟨⟨⟨-39093,8300⟩,⟨-2019,1334⟩,⟨-8861,2828⟩⟩,⟨-115,-136⟩,⟨⟨-39093,8300⟩,⟨-2019,1334⟩,⟨-8861,2828⟩⟩,⟨56,21⟩⟩,⟨⟨⟨15009,22914⟩,⟨37,-1725⟩,⟨-7303,1239⟩⟩,⟨-137,220⟩,⟨⟨15009,22914⟩,⟨37,-1725⟩,⟨-7303,1239⟩⟩,⟨99,20⟩⟩,⟨⟨⟨219,-374⟩,⟨-11,-22⟩,⟨-50,-60⟩⟩,⟨-39,-10⟩,⟨⟨219,-374⟩,⟨-11,-22⟩,⟨-50,-60⟩⟩,⟨2,-22⟩⟩,⟨⟨⟨429,-4804⟩,⟨11,-66⟩,⟨54,1283⟩⟩,⟨89,-94⟩,⟨⟨429,-4804⟩,⟨11,-66⟩,⟨54,1283⟩⟩,⟨54,2⟩⟩,⟨⟨⟨1563,-808⟩,⟨89,-4⟩,⟨54,-152⟩⟩,⟨77,28⟩,⟨⟨1563,-808⟩,⟨89,-4⟩,⟨54,-152⟩⟩,⟨-15,12⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨61,47⟩) ⟨61,47⟩ ⟨-2681111284,-380136188⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,4,39⟩ : Place 41) (⟨10,21,83⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨61,47⟩ ⟨-2681111284,-380136188⟩ (picked vs0 i).w && test right ⟨61,47⟩ ⟨-2681111284,-380136188⟩ (picked vs0 i).w) = true → i.val ∈ [0] := by decide +kernel
def vs1 : List (Rep ⟨1,0⟩ ⟨61,47⟩) := [⟨⟨⟨8748,-16435⟩,⟨-1124,368⟩,⟨3825,3752⟩⟩,⟨-27,-138⟩,⟨⟨1,1⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨79,0⟩⟩,⟨⟨⟨1974,-3933⟩,⟨496,569⟩,⟨-1946,570⟩⟩,⟨-276,-51⟩,⟨⟨0,0⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨12,-68⟩⟩,⟨⟨⟨-2120,-1159⟩,⟨35,42⟩,⟨439,-49⟩⟩,⟨12,3⟩,⟨⟨0,-1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-3,4⟩⟩,⟨⟨⟨-57121,-18908⟩,⟨1385,2664⟩,⟨10906,-11121⟩⟩,⟨189,264⟩,⟨⟨0,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨94,96⟩⟩,⟨⟨⟨-129502,-27701⟩,⟨2497,-5821⟩,⟨11242,29993⟩⟩,⟨147,432⟩,⟨⟨0,1⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-82,249⟩⟩,⟨⟨⟨-1524,14965⟩,⟨-727,-193⟩,⟨3103,-1800⟩⟩,⟨45,-12⟩,⟨⟨-1,-1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨4,6⟩⟩,⟨⟨⟨40697,116090⟩,⟨4068,5262⟩,⟨17536,24690⟩⟩,⟨33,690⟩,⟨⟨-1,0⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-219,-182⟩⟩,⟨⟨⟨1569,-13176⟩,⟨-500,545⟩,⟨2689,726⟩⟩,⟨165,-96⟩,⟨⟨0,0⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨18,1⟩⟩,⟨⟨⟨-10652,433⟩,⟨-1257,329⟩,⟨4225,856⟩⟩,⟨-177,438⟩,⟨⟨1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨180,-133⟩⟩,⟨⟨⟨-14673,77832⟩,⟨2922,-3422⟩,⟨-15911,-7123⟩⟩,⟨171,120⟩,⟨⟨0,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨-32,-153⟩⟩,⟨⟨⟨67660,13533⟩,⟨-2792,-304⟩,⟨-5146,3842⟩⟩,⟨12,-453⟩,⟨⟨-1,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-96,-151⟩⟩,⟨⟨⟨7895,4736⟩,⟨565,-26⟩,⟨1978,274⟩⟩,⟨-9,6⟩,⟨⟨-1,0⟩,⟨1,-1⟩,⟨0,0⟩⟩,⟨4,0⟩⟩,⟨⟨⟨-1105,966⟩,⟨84,6⟩,⟨-127,-386⟩⟩,⟨36,21⟩,⟨⟨1,-1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-5,-9⟩⟩,⟨⟨⟨4812,1917⟩,⟨-86,379⟩,⟨-879,-809⟩⟩,⟨-6,-39⟩,⟨⟨0,0⟩,⟨1,0⟩,⟨0,0⟩⟩,⟨12,-4⟩⟩,⟨⟨⟨42976,-23029⟩,⟨-2639,-234⟩,⟨2126,10944⟩⟩,⟨-126,-111⟩,⟨⟨0,-1⟩,⟨0,1⟩,⟨0,0⟩⟩,⟨-23,48⟩⟩,⟨⟨⟨-177179,161046⟩,⟨14299,-3065⟩,⟨-27800,-50358⟩⟩,⟨-651,594⟩,⟨⟨-1,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨-115,393⟩⟩,⟨⟨⟨-282,995⟩,⟨15,-82⟩,⟨-125,87⟩⟩,⟨-30,21⟩,⟨⟨1,1⟩,⟨0,-1⟩,⟨0,0⟩⟩,⟨18,-13⟩⟩,⟨⟨⟨-21615,85734⟩,⟨1160,-5731⟩,⟨-32925,-10573⟩⟩,⟨555,-24⟩,⟨⟨0,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨-63,236⟩⟩,⟨⟨⟨144826,-63309⟩,⟨-7421,-5782⟩,⟨-6085,21347⟩⟩,⟨642,-255⟩,⟨⟨-1,1⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨309,83⟩⟩,⟨⟨⟨-21781,30330⟩,⟨-204,3220⟩,⟨7269,-21261⟩⟩,⟨-45,222⟩,⟨⟨1,-1⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨25,-60⟩⟩,⟨⟨⟨-13414,-45937⟩,⟨2578,-513⟩,⟨-5709,9545⟩⟩,⟨-72,-105⟩,⟨⟨-1,0⟩,⟨-1,0⟩,⟨0,0⟩⟩,⟨7,39⟩⟩,⟨⟨⟨-2334,8721⟩,⟨-200,-90⟩,⟨806,-1456⟩⟩,⟨150,-9⟩,⟨⟨0,0⟩,⟨-1,1⟩,⟨0,0⟩⟩,⟨-52,-63⟩⟩,⟨⟨⟨42521,15026⟩,⟨-3190,-1279⟩,⟨-9023,16076⟩⟩,⟨-183,-90⟩,⟨⟨-1,0⟩,⟨-1,-1⟩,⟨0,0⟩⟩,⟨62,57⟩⟩,⟨⟨⟨-2123,1238⟩,⟨161,-11⟩,⟨-169,-776⟩⟩,⟨78,27⟩,⟨⟨0,-1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-7,-21⟩⟩,⟨⟨⟨-7192,11689⟩,⟨-581,-426⟩,⟨3074,-743⟩⟩,⟨-30,33⟩,⟨⟨0,1⟩,⟨1,1⟩,⟨0,0⟩⟩,⟨-3,13⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre1 : ∀ i, prepared (obj ⟨1,0⟩ ⟨61,47⟩ ⟨1,1⟩ ⟨-2681111284,-380136188⟩) ⟨61,47⟩ ⟨-2681111284,-380136188⟩ (picked vs1 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject1 : ∀ i j, Arrives (picked vs1 i).w (picked vs1 j) → i=j := by
  apply injectTags _ (⟨9,4,39⟩ : Place 41) (⟨10,21,83⟩ : Place 101) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc1 : ∀ i : Fin 25, (test left ⟨61,47⟩ ⟨-2681111284,-380136188⟩ (picked vs1 i).w && test right ⟨61,47⟩ ⟨-2681111284,-380136188⟩ (picked vs1 i).w) = true → i.val ∈ [] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨61,47⟩ ⟨-2681111284,-380136188⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-380136188,2681111284⟩ ⟨-688276732,996417276⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^5*(⟨23,8⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^4*(⟨23,8⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,-1⟩) (q:=⟨2,1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (otherFive _ _) 4) (cpCert ⟨2,-4⟩ (by decide))) (loses (oddOk (p:=593) (n:=7) (j:=3058211679535296535680) (m:=(⟨23,8⟩:G)^5) (by decide) (by decide) (by decide) ⟨23,8⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨-3794740,350257⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (scalarRule _ _ (by decide))
  case hb => exact cpCert ⟨1,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨61,47⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨61,47⟩) ⟨61,47⟩ ⟨-2681111284,-380136188⟩ := by
  apply noExit φ S _ _ _ vs0 [0] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny1 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨61,47⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (obj ⟨1,0⟩ ⟨61,47⟩ ⟨1,1⟩ ⟨-2681111284,-380136188⟩) ⟨61,47⟩ ⟨-2681111284,-380136188⟩ := by
  apply noExit φ S _ _ _ vs1 [] inject1 pre1 loc1
  intro i hi
  simp at hi
end F153
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done153 (clh : Squarefree ((⟨1,0⟩:G)*⟨61,47⟩) → Short ⟨1,0⟩ ⟨61,47⟩) : ¬ bad ⟨61,47⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨61,47⟩:G) := (sfTwo ⟨1,-1⟩ ⟨7,54⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,-1⟩ ⟨-8,23⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨61,47⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨61,47⟩) _ ⟨1,0⟩ ⟨1,1⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F153.deny0 φ S
  · right; right; exact F153.deny1 φ S
namespace F154
def vs0 : List (Rep ⟨1,0⟩ ⟨77,1⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨1964,-2047⟩,⟨159,367⟩,⟨-1978,1556⟩⟩,⟨-180,-181⟩,⟨⟨1964,-2047⟩,⟨159,367⟩,⟨-1978,1556⟩⟩,⟨10,-185⟩⟩,⟨⟨⟨-11187,-3034⟩,⟨448,-486⟩,⟨689,2767⟩⟩,⟨25,82⟩,⟨⟨-11187,-3034⟩,⟨448,-486⟩,⟨689,2767⟩⟩,⟨31,-38⟩⟩,⟨⟨⟨22377,-28088⟩,⟨1224,-1588⟩,⟨5323,-6651⟩⟩,⟨49,-84⟩,⟨⟨22377,-28088⟩,⟨1224,-1588⟩,⟨5323,-6651⟩⟩,⟨-12,-27⟩⟩,⟨⟨⟨544,-365⟩,⟨-27,-16⟩,⟨19,132⟩⟩,⟨14,15⟩,⟨⟨544,-365⟩,⟨-27,-16⟩,⟨19,132⟩⟩,⟨2,9⟩⟩,⟨⟨⟨-2325,-1782⟩,⟨40,-104⟩,⟨-187,181⟩⟩,⟨-21,70⟩,⟨⟨-2325,-1782⟩,⟨40,-104⟩,⟨-187,181⟩⟩,⟨-15,-22⟩⟩,⟨⟨⟨-1497,-5722⟩,⟨-219,231⟩,⟨1334,363⟩⟩,⟨52,27⟩,⟨⟨-1497,-5722⟩,⟨-219,231⟩,⟨1334,363⟩⟩,⟨31,2⟩⟩,⟨⟨⟨-1015,-602⟩,⟨-32,0⟩,⟨231,170⟩⟩,⟨-10,-77⟩,⟨⟨-1015,-602⟩,⟨-32,0⟩,⟨231,170⟩⟩,⟨1,26⟩⟩,⟨⟨⟨-752,-243⟩,⟨-144,-26⟩,⟨-441,294⟩⟩,⟨23,42⟩,⟨⟨-752,-243⟩,⟨-144,-26⟩,⟨-441,294⟩⟩,⟨-1,-18⟩⟩,⟨⟨⟨-1333,-562⟩,⟨-61,-24⟩,⟨-365,-237⟩⟩,⟨11,-70⟩,⟨⟨-1333,-562⟩,⟨-61,-24⟩,⟨-365,-237⟩⟩,⟨21,14⟩⟩,⟨⟨⟨-149031,-97162⟩,⟨-3160,-4890⟩,⟨-27597,-458⟩⟩,⟨932,245⟩,⟨⟨-149031,-97162⟩,⟨-3160,-4890⟩,⟨-27597,-458⟩⟩,⟨-44,25⟩⟩,⟨⟨⟨-1843,1198⟩,⟨-50,115⟩,⟨-146,198⟩⟩,⟨19,14⟩,⟨⟨-1843,1198⟩,⟨-50,115⟩,⟨-146,198⟩⟩,⟨-10,-9⟩⟩,⟨⟨⟨390,717⟩,⟨16,-87⟩,⟨508,-70⟩⟩,⟨74,29⟩,⟨⟨390,717⟩,⟨16,-87⟩,⟨508,-70⟩⟩,⟨9,10⟩⟩,⟨⟨⟨2522,3825⟩,⟨142,211⟩,⟨603,906⟩⟩,⟨-30,1⟩,⟨⟨2522,3825⟩,⟨142,211⟩,⟨603,906⟩⟩,⟨-12,-11⟩⟩,⟨⟨⟨666,-109⟩,⟨-24,-27⟩,⟨-55,149⟩⟩,⟨-12,-13⟩,⟨⟨666,-109⟩,⟨-24,-27⟩,⟨-55,149⟩⟩,⟨-3,-3⟩⟩,⟨⟨⟨-89665,-86732⟩,⟨-730,-1453⟩,⟨-2873,28997⟩⟩,⟨-1175,-622⟩,⟨⟨-89665,-86732⟩,⟨-730,-1453⟩,⟨-2873,28997⟩⟩,⟨146,423⟩⟩,⟨⟨⟨-6124,355⟩,⟨310,-357⟩,⟨920,2364⟩⟩,⟨-210,-43⟩,⟨⟨-6124,355⟩,⟨310,-357⟩,⟨920,2364⟩⟩,⟨-75,2⟩⟩,⟨⟨⟨1229,2384⟩,⟨14,-85⟩,⟨957,-100⟩⟩,⟨-21,74⟩,⟨⟨1229,2384⟩,⟨14,-85⟩,⟨957,-100⟩⟩,⟨13,-6⟩⟩,⟨⟨⟨-793,142⟩,⟨32,35⟩,⟨75,-188⟩⟩,⟨-17,-2⟩,⟨⟨-793,142⟩,⟨32,35⟩,⟨75,-188⟩⟩,⟨3,5⟩⟩,⟨⟨⟨-1616,5699⟩,⟨-220,-197⟩,⟨1176,-663⟩⟩,⟨80,-93⟩,⟨⟨-1616,5699⟩,⟨-220,-197⟩,⟨1176,-663⟩⟩,⟨-12,52⟩⟩,⟨⟨⟨4864,793⟩,⟨-29,-58⟩,⟨126,1079⟩⟩,⟨4,-89⟩,⟨⟨4864,793⟩,⟨-29,-58⟩,⟨126,1079⟩⟩,⟨13,8⟩⟩,⟨⟨⟨-942,-1943⟩,⟨-76,99⟩,⟨482,69⟩⟩,⟨10,-27⟩,⟨⟨-942,-1943⟩,⟨-76,99⟩,⟨482,69⟩⟩,⟨-16,-5⟩⟩,⟨⟨⟨-4996,-3541⟩,⟨-318,-166⟩,⟨-1170,-623⟩⟩,⟨55,22⟩,⟨⟨-4996,-3541⟩,⟨-318,-166⟩,⟨-1170,-623⟩⟩,⟨11,-8⟩⟩,⟨⟨⟨-768,-165⟩,⟨-34,-26⟩,⟨-99,-43⟩⟩,⟨0,1⟩,⟨⟨-768,-165⟩,⟨-34,-26⟩,⟨-99,-43⟩⟩,⟨0,0⟩⟩,⟨⟨⟨8045,-5478⟩,⟨362,-166⟩,⟨1198,-1294⟩⟩,⟨25,22⟩,⟨⟨8045,-5478⟩,⟨362,-166⟩,⟨1198,-1294⟩⟩,⟨-3,14⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨77,1⟩) ⟨77,1⟩ ⟨2702219212,175705916⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,10,25⟩ : Place 41) (⟨32,9,3⟩ : Place 41) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨77,1⟩ ⟨2702219212,175705916⟩ (picked vs0 i).w && test right ⟨77,1⟩ ⟨2702219212,175705916⟩ (picked vs0 i).w) = true → i.val ∈ [2] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut2 : Reject ⟨77,1⟩ ⟨2702219212,175705916⟩ (3*(picked vs0 ⟨2,by decide⟩).t) (picked vs0 ⟨2,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨2702219212,175705916⟩ ⟨1116028868,-470161476⟩ ⟨1,0⟩ _ ⟨⟨1175243201,763781350⟩,⟨218611044,1302084200⟩,⟨-635766725,-790727163⟩⟩ 172783
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^5*(⟨23,8⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,1⟩:G)^4*(⟨23,8⟩:G)^5) (by decide) (by decide) (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 4) (cpCert ⟨-4,2⟩ (by decide))) (loses (oddOk (p:=593) (n:=7) (j:=3058211679535296535680) (m:=(⟨23,8⟩:G)^5) (by decide) (by decide) (by decide) ⟨23,8⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨3352397,1432566⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (rule _ _ _ ⟨⟨-300,164⟩,⟨595,-272⟩,⟨242,90⟩⟩ ⟨⟨274,-588⟩,⟨648,-388⟩,⟨-659,401⟩⟩ ⟨⟨1121,225⟩,⟨693,205⟩,⟨130,669⟩⟩ ⟨-196,303⟩ ⟨1465,1104⟩ ⟨630,1645⟩ (by decide +kernel))
  case hb => exact cpCert ⟨-1076889047,-1565442864⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨77,1⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨77,1⟩) ⟨77,1⟩ ⟨2702219212,175705916⟩ := by
  apply noExit φ S _ _ _ vs0 [2] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨2,by decide⟩ := Fin.ext hi
    exact cut2
end F154
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done154 (clh : Squarefree ((⟨1,0⟩:G)*⟨77,1⟩) → Short ⟨1,0⟩ ⟨77,1⟩) : ¬ bad ⟨77,1⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨77,1⟩:G) := (sfTwo ⟨1,-1⟩ ⟨38,39⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,1⟩ ⟨23,8⟩ (by decide) (cp (by decide)) (by decide) (sfPrime (by decide))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨77,1⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨77,1⟩) _ ⟨1,0⟩ ⟨2,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F154.deny0 φ S
  · right;left;unfold multiple;decide
namespace F155
def vs0 : List (Rep ⟨1,0⟩ ⟨55,55⟩) := [⟨⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨1,0⟩,⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩⟩,⟨⟨⟨252,2945⟩,⟨74,-147⟩,⟨-700,-126⟩⟩,⟨28,5⟩,⟨⟨252,2945⟩,⟨74,-147⟩,⟨-700,-126⟩⟩,⟨14,12⟩⟩,⟨⟨⟨1063,-532⟩,⟨21,54⟩,⟨-152,252⟩⟩,⟨31,-86⟩,⟨⟨1063,-532⟩,⟨21,54⟩,⟨-152,252⟩⟩,⟨-1,26⟩⟩,⟨⟨⟨-1211,2830⟩,⟨96,-172⟩,⟨-480,-91⟩⟩,⟨-56,-45⟩,⟨⟨-1211,2830⟩,⟨96,-172⟩,⟨-480,-91⟩⟩,⟨37,11⟩⟩,⟨⟨⟨-3112,2277⟩,⟨-60,221⟩,⟨-651,839⟩⟩,⟨16,11⟩,⟨⟨-3112,2277⟩,⟨-60,221⟩,⟨-651,839⟩⟩,⟨-7,-8⟩⟩,⟨⟨⟨873,4352⟩,⟨155,190⟩,⟨446,980⟩⟩,⟨51,-4⟩,⟨⟨873,4352⟩,⟨155,190⟩,⟨446,980⟩⟩,⟨11,-7⟩⟩,⟨⟨⟨-1048,-17265⟩,⟨-280,707⟩,⟨4462,-554⟩⟩,⟨-242,-115⟩,⟨⟨-1048,-17265⟩,⟨-280,707⟩,⟨4462,-554⟩⟩,⟨119,14⟩⟩,⟨⟨⟨1211,2830⟩,⟨96,172⟩,⟨91,480⟩⟩,⟨56,-45⟩,⟨⟨1211,2830⟩,⟨96,172⟩,⟨91,480⟩⟩,⟨-19,34⟩⟩,⟨⟨⟨1002,-487⟩,⟨-18,-25⟩,⟨-259,-328⟩⟩,⟨34,89⟩,⟨⟨1002,-487⟩,⟨-18,-25⟩,⟨-259,-328⟩⟩,⟨-12,-33⟩⟩,⟨⟨⟨-170,239⟩,⟨14,-11⟩,⟨-46,-36⟩⟩,⟨10,11⟩,⟨⟨-170,239⟩,⟨14,-11⟩,⟨-46,-36⟩⟩,⟨-7,1⟩⟩,⟨⟨⟨0,-26731⟩,⟨1467,0⟩,⟨-4428,4428⟩⟩,⟨0,1⟩,⟨⟨0,-26731⟩,⟨1467,0⟩,⟨-4428,4428⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-1638,1735⟩,⟨131,-30⟩,⟨-251,-462⟩⟩,⟨38,5⟩,⟨⟨-1638,1735⟩,⟨131,-30⟩,⟨-251,-462⟩⟩,⟨19,18⟩⟩,⟨⟨⟨-1002,-487⟩,⟨-18,25⟩,⟨328,259⟩⟩,⟨-34,89⟩,⟨⟨-1002,-487⟩,⟨-18,25⟩,⟨328,259⟩⟩,⟨-12,33⟩⟩,⟨⟨⟨2709,-8190⟩,⟨-337,309⟩,⟨1628,1157⟩⟩,⟨44,65⟩,⟨⟨2709,-8190⟩,⟨-337,309⟩,⟨1628,1157⟩⟩,⟨-45,23⟩⟩,⟨⟨⟨252,-2945⟩,⟨-74,-147⟩,⟨-126,-700⟩⟩,⟨28,-5⟩,⟨⟨252,-2945⟩,⟨-74,-147⟩,⟨-126,-700⟩⟩,⟨-14,-7⟩⟩,⟨⟨⟨0,-1⟩,⟨-9,0⟩,⟨-27,27⟩⟩,⟨0,1⟩,⟨⟨0,-1⟩,⟨-9,0⟩,⟨-27,27⟩⟩,⟨0,0⟩⟩,⟨⟨⟨-2277,3112⟩,⟨221,-60⟩,⟨-651,-839⟩⟩,⟨11,16⟩,⟨⟨-2277,3112⟩,⟨221,-60⟩,⟨-651,-839⟩⟩,⟨-9,3⟩⟩,⟨⟨⟨-8190,2709⟩,⟨-309,337⟩,⟨-1628,1157⟩⟩,⟨-65,-44⟩,⟨⟨-8190,2709⟩,⟨-309,337⟩,⟨-1628,1157⟩⟩,⟨-20,-21⟩⟩,⟨⟨⟨3915,2296⟩,⟨184,-74⟩,⟨1291,-92⟩⟩,⟨-70,59⟩,⟨⟨3915,2296⟩,⟨184,-74⟩,⟨1291,-92⟩⟩,⟨10,-12⟩⟩,⟨⟨⟨-1048,17265⟩,⟨280,707⟩,⟨-554,4462⟩⟩,⟨-242,115⟩,⟨⟨-1048,17265⟩,⟨280,707⟩,⟨-554,4462⟩⟩,⟨119,-14⟩⟩,⟨⟨⟨-199732,29307⟩,⟨3796,-9454⟩,⟨-54041,-69110⟩⟩,⟨-1079,286⟩,⟨⟨-199732,29307⟩,⟨3796,-9454⟩,⟨-54041,-69110⟩⟩,⟨-541,-28⟩⟩,⟨⟨⟨170,239⟩,⟨14,11⟩,⟨36,46⟩⟩,⟨-10,11⟩,⟨⟨170,239⟩,⟨14,11⟩,⟨36,46⟩⟩,⟨-7,-1⟩⟩,⟨⟨⟨4617,-732⟩,⟨20,359⟩,⟨-686,-1057⟩⟩,⟨-11,-36⟩,⟨⟨4617,-732⟩,⟨20,359⟩,⟨-686,-1057⟩⟩,⟨17,-8⟩⟩,⟨⟨⟨532,-1063⟩,⟨54,21⟩,⟨-152,-252⟩⟩,⟨-86,31⟩,⟨⟨532,-1063⟩,⟨54,21⟩,⟨-152,-252⟩⟩,⟨1,26⟩⟩,⟨⟨⟨1735,-1638⟩,⟨30,-131⟩,⟨251,-462⟩⟩,⟨-5,-38⟩,⟨⟨1735,-1638⟩,⟨30,-131⟩,⟨251,-462⟩⟩,⟨-19,18⟩⟩]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma pre0 : ∀ i, prepared (1 : Cb (⟨1,0⟩:G) ⟨55,55⟩) ⟨55,55⟩ ⟨-2013137500,-2013137500⟩ (picked vs0 i) := by unfold prepared passesRep ready multiple; decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma inject0 : ∀ i j, Arrives (picked vs0 i).w (picked vs0 j) → i=j := by
  apply injectTags _ (⟨9,5,28⟩ : Place 41) (⟨32,36,6⟩ : Place 41) <;> first | unfold fine; decide +kernel | decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma loc0 : ∀ i : Fin 25, (test left ⟨55,55⟩ ⟨-2013137500,-2013137500⟩ (picked vs0 i).w && test right ⟨55,55⟩ ⟨-2013137500,-2013137500⟩ (picked vs0 i).w) = true → i.val ∈ [0] := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma cut0 : Reject ⟨55,55⟩ ⟨-2013137500,-2013137500⟩ (3*(picked vs0 ⟨0,by decide⟩).t) (picked vs0 ⟨0,by decide⟩).w := by
  apply rejectLarge _ _ _ ⟨-2013137500,2013137500⟩ ⟨-402627500,402627500⟩ ⟨1,0⟩ _ ⟨⟨1,0⟩,⟨0,0⟩,⟨0,0⟩⟩ 5757
  case ho => exact fixLost ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^5*(⟨2,1⟩:G)^5*(⟨11,0⟩:G)^5) ((⟨1,-1⟩:G)^5*(⟨2,-1⟩:G)^4*(⟨2,1⟩:G)^4*(⟨11,0⟩:G)^5) (by decide) (by decide) (losses (losses (losses (loses (evenGood (m:=(⟨1,-1⟩:G)^5) (divCert (by decide)) (divCert (by decide)) _ _)) (lost5 (p:=⟨2,-1⟩) (q:=⟨2,1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (otherFive _ _) 4) (cpCert ⟨2,-4⟩ (by decide))) (lost5 (p:=⟨2,1⟩) (q:=⟨2,-1⟩) (fromPrime (by decide)) (by decide) (cpCert ⟨-1,0⟩ (by decide)) (special5 _ _) 4) (cpCert ⟨-8,-10⟩ (by decide))) (loses (oddOk (p:=11) (n:=7) (j:=42871776) (m:=(⟨11,0⟩:G)^5) (by decide) (by decide) (by decide) ⟨11,0⟩ (divCert (by decide)) (divCert (by decide)) (divCert (by decide)))) (cpCert ⟨46737,46737⟩ (by decide)))
  case boosted => exact by unfold boost;exact ⟨isCoprime_one_right,.inl rfl⟩
  case cut => exact (scalarRule _ _ (by decide))
  case hb => exact cpCert ⟨1,0⟩ (by decide +kernel)
  case hc' => exact cp (by decide)
  case shape => unfold Shape; decide
  case hf => unfold fit; decide +kernel
  all_goals try apply divCert
  all_goals decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma deny0 {K : Type} [Field K] [NumberField K] (φ : Cb (⟨1,0⟩:G) ⟨55,55⟩ →+* 𝓞 K) (S : Setup φ) :
    ¬ Exits (1 : Cb (⟨1,0⟩:G) ⟨55,55⟩) ⟨55,55⟩ ⟨-2013137500,-2013137500⟩ := by
  apply noExit φ S _ _ _ vs0 [0] inject0 pre0 loc0
  intro i hi
  simp at hi
  · obtain rfl : i = ⟨0,by decide⟩ := Fin.ext hi
    exact cut0
end F155
set_option maxRecDepth 12000 in
set_option maxHeartbeats 100000000 in
lemma done155 (clh : Squarefree ((⟨1,0⟩:G)*⟨55,55⟩) → Short ⟨1,0⟩ ⟨55,55⟩) : ¬ bad ⟨55,55⟩ := by
  have he : Squarefree (⟨1,0⟩:G) := (by exact IsUnit.squarefree (Zsqrtd.norm_eq_one_iff.mp (by decide)))
  have hf : Squarefree (⟨55,55⟩:G) := (sfTwo ⟨1,-1⟩ ⟨0,55⟩ (by decide) (cp (by decide)) (by decide) (sfTwo ⟨2,-1⟩ ⟨-11,22⟩ (by decide) (cpCert ⟨7,9⟩ (by decide)) (by decide) (sfTwo ⟨2,1⟩ ⟨0,11⟩ (by decide) (cp (by decide)) (by decide) (inertSF 11 ⟨0,1⟩ (by decide) (by decide) (by decide) (by decide)))))
  have hp : IsCoprime (⟨1,0⟩:G) ⟨55,55⟩ := (cp (by decide))
  have hh := clh (squarefree_mul_iff.mpr ⟨hp.isRelPrime,he,hf⟩)
  obtain ⟨K,_,_,φ,S⟩ := construct (by decide) he hf hp
    (lower hh (mul_ne_zero he.ne_zero hf.ne_zero))
  apply splitCase (e:=⟨1,0⟩) (f:=⟨55,55⟩) _ ⟨1,0⟩ ⟨1,2⟩ (by decide) (by decide)
    (by unfold multiple;decide)
  · exact F155.deny0 φ S
  · right;left;unfold multiple;decide
end ST.Cb
