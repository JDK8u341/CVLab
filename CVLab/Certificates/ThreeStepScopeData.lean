import CVLab.ThreeStepReplay

namespace CVLab

open BoundaryMachine

set_option maxRecDepth 40000
set_option maxHeartbeats 60000000

def threeStepForward : Nat := 0x208208000000000000000000000000000000410410000000000000000000000000000000820820000000000000000000000000000000041041000000000000000000082082000000208208000000041041000000041041000000410410000000041041000000082082000000820820000000041041000000514514000000041041000000041041000000000000041041208208000000041041000000000000208208514514000000041041000000000000104104a28a28000000041041000000000000208208145145000000041041000000082082041041208208000000145145000000041041208208514514000000041041000000082082104104a28a28000000041041000000514514208208145145000000041041000000000000041041208208000000041041000000000000208208410410000000041041000000000000104104820820000000041041000000000000208208041041000000041041000000000000000000208208000000041041000000000000000000410410000000041041000000000000000000820820000000041041000000000000000000041041000000041041

private def rightPorts : Array (QuietPort 2) :=
  #[0, 6, 12, 18, 48, 54, 60, 66, 144, 150, 156, 162, 197, 203, 209, 215,
    288, 294, 300, 306, 340, 346, 352, 358, 432, 438, 444, 450, 483, 489, 495, 501,
    576, 582, 588, 594, 624, 630, 636, 642, 651, 657, 663, 669, 720, 726, 732, 738,
    773, 779, 785, 791, 794, 800, 806, 812, 864, 870, 876, 882, 916, 922, 928, 934,
    939, 945, 951, 957, 1008, 1014, 1020, 1026, 1059, 1065, 1071, 1077, 1080, 1086, 1092, 1098,
    1152, 1158, 1164, 1170, 1200, 1202, 1206, 1208, 1212, 1214, 1218, 1220, 1227, 1233, 1239, 1245,
    1250, 1252, 1256, 1258, 1262, 1264, 1268, 1270, 1296, 1302, 1308, 1314, 1347, 1349, 1353, 1355,
    1359, 1361, 1365, 1367, 1370, 1376, 1382, 1388, 1393, 1399, 1405, 1411, 1440, 1446, 1452, 1458,
    1490, 1492, 1496, 1498, 1502, 1504, 1508, 1510, 1515, 1521, 1527, 1533, 1536, 1542, 1548, 1554,
    1584, 1586, 1590, 1592, 1596, 1598, 1602, 1604, 1635, 1641, 1647, 1653, 1656, 1662, 1668, 1674,
    1681, 1687, 1693, 1699, 1728, 1734, 1740, 1746, 1776, 1778, 1782, 1784, 1788, 1790, 1794, 1796,
    1803, 1809, 1815, 1821, 1872, 1878, 1884, 1890, 1923, 1925, 1929, 1931, 1935, 1937, 1941, 1943,
    1946, 1952, 1958, 1964, 2016, 2022, 2028, 2034, 2066, 2068, 2072, 2074, 2078, 2080, 2084, 2086,
    2091, 2097, 2103, 2109, 2160, 2166, 2172, 2178, 2211, 2217, 2223, 2229, 2232, 2238, 2244, 2250,
    2304, 2310, 2316, 2322, 2352, 2358, 2364, 2370, 2402, 2404, 2408, 2410, 2414, 2416, 2420, 2422,
    2448, 2454, 2460, 2466, 2501, 2507, 2513, 2519, 2545, 2551, 2557, 2563, 2592, 2598, 2604, 2610,
    2644, 2650, 2656, 2662, 2688, 2694, 2700, 2706, 2736, 2742, 2748, 2754, 2787, 2793, 2799, 2805,
    2833, 2839, 2845, 2851, 2928, 2934, 2940, 2946, 3077, 3083, 3089, 3095, 3220, 3226, 3232, 3238,
    3363, 3369, 3375, 3381]

def threeStepForwardAt (i : Fin 292) : QuietPort 2 := rightPorts[i.val]!

def threeStepIndex : QuietPortIndex 2 165 where
  ports := #[0, 12, 48, 54, 60, 66, 144, 215, 576, 588, 624, 630, 636, 642, 651, 657,
    663, 669, 720, 726, 732, 738, 773, 779, 791, 794, 800, 806, 812, 1152, 1164, 1200,
    1202, 1206, 1208, 1212, 1214, 1218, 1220, 1227, 1233, 1239, 1245, 1250, 1252, 1256, 1258, 1262,
    1264, 1268, 1270, 1296, 1302, 1308, 1347, 1349, 1353, 1355, 1365, 1367, 1376, 1382, 1388, 1393,
    1399, 1411, 1440, 1508, 1510, 1527, 1548, 1584, 1586, 1590, 1592, 1602, 1604, 1635, 1653, 1656,
    1668, 1674, 1681, 1699, 1728, 1776, 1778, 1782, 1784, 1788, 1790, 1803, 1809, 1821, 1872, 1878,
    1884, 1890, 1923, 1925, 1929, 1931, 1935, 1937, 1941, 1943, 1946, 1952, 1958, 1964, 2016, 2034,
    2066, 2068, 2078, 2080, 2084, 2086, 2091, 2097, 2103, 2304, 2316, 2352, 2358, 2370, 2402, 2404,
    2420, 2422, 2448, 2454, 2501, 2519, 2545, 2551, 2563, 2592, 2598, 2604, 2644, 2656, 2662, 2688,
    2700, 2706, 2736, 2742, 2748, 2754, 2787, 2793, 2799, 2805, 2833, 2839, 2851, 2928, 2934, 2946,
    3077, 3095, 3220, 3232, 3238]
  positionWidth := 8
  positions := 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a4a5a5a5a5a5a3a5a5a5a5a5a5a5a5a5a5a5a2a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a1a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a0a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a59fa5a5a5a5a5a5a5a5a5a5a59ea5a5a5a5a59da5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a59ca5a5a5a5a5a5a5a5a5a5a59ba5a5a5a5a59aa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a599a5a5a5a5a598a5a5a5a5a597a5a5a5a5a596a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a595a5a5a5a5a594a5a5a5a5a593a5a5a5a5a592a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a591a5a5a5a5a590a5a5a5a5a5a5a5a5a5a5a58fa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a58ea5a5a5a5a58da5a5a5a5a5a5a5a5a5a5a58ca5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a58ba5a5a5a5a58aa5a5a5a5a589a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a588a5a5a5a5a5a5a5a5a5a5a587a5a5a5a5a586a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a585a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a584a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a583a5a5a5a5a582a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a581a580a5a5a5a5a5a5a5a5a5a5a5a5a5a5a57fa57ea5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a57da5a5a5a5a5a5a5a5a5a5a57ca5a5a5a5a57ba5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a57aa5a5a5a5a5a5a5a5a5a5a579a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a578a5a5a5a5a577a5a5a5a5a576a5a5a5a575a574a5a5a573a572a5a5a5a5a5a5a5a5a571a570a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a56fa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a56ea5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a56da5a5a5a5a56ca5a5a5a5a56ba5a5a5a5a56aa5a569a568a5a5a567a566a5a5a565a564a5a5a563a562a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a561a5a5a5a5a560a5a5a5a5a55fa5a5a5a5a55ea5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a55da5a5a5a5a5a5a5a5a5a5a55ca5a5a5a5a55ba5a5a5a5a5a5a5a5a5a5a5a55aa559a5a5a558a557a5a5a556a555a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a554a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a553a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a552a5a5a5a5a5a551a5a5a5a5a550a5a5a5a5a5a5a5a5a5a5a54fa5a54ea5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a54da5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a54ca54ba5a5a5a5a5a5a5a5a54aa549a5a5a548a547a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a546a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a545a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a544a543a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a542a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a541a5a5a5a5a5a5a5a5a5a5a540a5a5a5a5a53fa5a5a5a53ea5a5a5a5a53da5a5a5a5a53ca5a5a5a5a5a5a5a53ba53aa5a5a5a5a5a5a5a5a539a538a5a5a537a536a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a535a5a5a5a5a534a5a5a5a5a533a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a532a531a5a5a530a52fa5a5a52ea52da5a5a52ca52ba5a5a5a52aa5a5a5a5a529a5a5a5a5a528a5a5a5a5a527a5a5a5a5a5a526a525a5a5a524a523a5a5a522a521a5a5a520a51fa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a51ea5a5a5a5a5a5a5a5a5a5a51da5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a51ca5a5a5a5a51ba5a5a5a5a51aa5a5a5a5a519a5a518a5a5a5a5a5a5a5a5a5a5a517a5a5a5a5a516a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a515a5a5a5a5a514a5a5a5a5a513a5a5a5a5a512a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a511a5a5a5a5a510a5a5a5a5a50fa5a5a5a5a50ea5a5a5a5a5a5a5a50da5a5a5a5a50ca5a5a5a5a50ba5a5a5a5a50aa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a509a5a5a5a5a5a5a5a5a5a5a508a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a507a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a506a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a505a5a5a5a5a504a5a5a5a5a503a5a5a5a5a502a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a501a5a5a5a5a5a5a5a5a5a5a500

theorem threeStepForward_cases (raw : QuietPort 2) (present : threeStepForward.testBit raw.val = true) :
    ∃ i : Fin 292, threeStepForwardAt i = raw := by
  have packed : packStateSet (List.ofFn threeStepForwardAt) = threeStepForward := by decide +kernel
  rw [← packed, packStateSet_bit] at present
  obtain ⟨p,given,eq⟩ := present
  obtain ⟨i,fromList⟩ := List.mem_ofFn.mp given
  exact ⟨i,fromList.trans (Fin.ext eq)⟩

theorem threeStepIndex_inverse : ∀ i : Fin 165,
    threeStepIndex.lookup (threeStepIndex.portAt i) = some i := by
  decide +kernel

theorem threeStepIndex_forward : ∀ i : Fin 165,
    threeStepForward.testBit (threeStepIndex.portAt i).val = true := by
  decide +kernel

theorem threeStepForward_starts (p : QuietPort 2) (boundary : quietRightBoundary p = true) :
    threeStepForward.testBit p.val = true := by
  have zeros := (quietRightBoundary_exact p).mp boundary
  have first : quietPrefix (quietPrefix p) = 0 := by
    have known := zeros (0 : Fin 1).castSucc.castSucc
    rw [quietHistory_prefix (later := 1), quietHistory_prefix (later := 0)] at known
    exact known
  have second : (quietLast (quietPrefix p)).2 = 0 := by
    have known := zeros (Fin.last 1).castSucc
    simpa only [quietHistory_prefix, quietHistory_last] using known
  have third : (quietLast p).2 = 0 := by
    simpa only [quietHistory_last] using zeros (Fin.last 2)
  have rebuilt : quietAppend (quietAppend (0 : QuietPort 0) ((quietLast (quietPrefix p)).1,0))
      ((quietLast p).1,0) = p := by
    have inner : quietAppend (0 : QuietPort 0) ((quietLast (quietPrefix p)).1,0) = quietPrefix p := by
      calc
        _ = quietAppend (quietPrefix (quietPrefix p)) (quietLast (quietPrefix p)) := by
          rw [first, ← (show ((quietLast (quietPrefix p)).1,0) = quietLast (quietPrefix p) from Prod.ext rfl second.symm)]
        _ = _ := quietAppend_parts _
    rw [inner]
    have letter : ((quietLast p).1,0) = quietLast p := Prod.ext rfl third.symm
    rw [letter]
    exact quietAppend_parts p
  have base : ∀ a b : Fin 4, threeStepForward.testBit
      (quietAppend (quietAppend (0 : QuietPort 0) (a,0)) (b,0)).val = true := by decide +kernel
  exact rebuilt ▸ base _ _

private def leftCheck (i : Fin 292) : Bool :=
  !quietLeftBoundary (threeStepForwardAt i) || (threeStepIndex.lookup (threeStepForwardAt i)).isSome

private theorem leftChecked0 : ∀ i : Fin 16,
    leftCheck ⟨0 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked1 : ∀ i : Fin 16,
    leftCheck ⟨16 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked2 : ∀ i : Fin 16,
    leftCheck ⟨32 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked3 : ∀ i : Fin 16,
    leftCheck ⟨48 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked4 : ∀ i : Fin 16,
    leftCheck ⟨64 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked5 : ∀ i : Fin 16,
    leftCheck ⟨80 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked6 : ∀ i : Fin 16,
    leftCheck ⟨96 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked7 : ∀ i : Fin 16,
    leftCheck ⟨112 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked8 : ∀ i : Fin 16,
    leftCheck ⟨128 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked9 : ∀ i : Fin 16,
    leftCheck ⟨144 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked10 : ∀ i : Fin 16,
    leftCheck ⟨160 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked11 : ∀ i : Fin 16,
    leftCheck ⟨176 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked12 : ∀ i : Fin 16,
    leftCheck ⟨192 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked13 : ∀ i : Fin 16,
    leftCheck ⟨208 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked14 : ∀ i : Fin 16,
    leftCheck ⟨224 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked15 : ∀ i : Fin 16,
    leftCheck ⟨240 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked16 : ∀ i : Fin 16,
    leftCheck ⟨256 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked17 : ∀ i : Fin 16,
    leftCheck ⟨272 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked18 : ∀ i : Fin 4,
    leftCheck ⟨288 + i.val, by have := i.isLt; omega⟩ = true := by
  decide +kernel

private theorem leftChecked (state : Fin 292) : leftCheck state = true := by
  refine endpoint_verify_blocks (blockSize := 16) (by decide) leftCheck ?_ state
  intro ⟨b, bounded⟩
  have alternatives : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨
    b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨
    b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨
    b = 18 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro offset inside
    exact leftChecked0 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked1 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked2 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked3 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked4 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked5 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked6 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked7 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked8 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked9 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked10 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked11 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked12 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked13 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked14 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked15 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked16 ⟨offset.val, by omega⟩
  · intro offset inside
    exact leftChecked17 ⟨offset.val, by omega⟩
  · intro offset inside
    change 288 + offset.val < 292 at inside
    exact leftChecked18 ⟨offset.val, by omega⟩

theorem threeStepIndex_ends (p : QuietPort 2) (reach : threeStepForward.testBit p.val = true)
    (boundary : quietLeftBoundary p = true) : (threeStepIndex.lookup p).isSome = true := by
  obtain ⟨i,rfl⟩ := threeStepForward_cases p reach
  have yes := leftChecked i
  simpa only [leftCheck, boundary, Bool.not_true, Bool.false_or] using yes

end CVLab
