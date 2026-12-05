# 전방 기질도 희박해질 때 종양 침윤파가 도달하는 속도

Colson 등의 종양 침윤 방정식에서 세포외기질(extracellular matrix, ECM) 분해율 $\kappa$가 커질 때 전방 기질 밀도 $d$도 변하게 했다. $c_*(\kappa,d)$는 주어진 조건에서 가능한 진행파 속도의 하한이다. $x=\log\kappa$, $Y=x^2(2-c_*)$, $S=x^2d$로 쓰면 기질이 얼마나 희박한지에 따라 $Y$의 극한이 달라진다. $0<d<1$이고 $x\to\infty$로 보낸다. 경로 $d(x)$의 연속성은 필요하지 않다. [원문 식 (2.11)·§3.5](https://arxiv.org/html/2107.11106#S3.SS5) · [원문 §5](https://arxiv.org/html/2107.11106#S5)

| 기질 밀도가 변하는 조건 | 정규화한 속도 차 $Y$ |
|---|---|
| $S\to0$ | $Y\to0$ |
| $S\to\infty$, 충분히 큰 $x$에서 $d\le D<1$ | $Y\to\pi^2$ |
| $S\to\lambda$, $0<\lambda<\infty$ | $\min(1,\lambda e^{-4})/64\le\liminf Y\le\limsup Y\le\min(\lambda,\pi^2)$ |

따라서 $d=(\log\kappa)^{-3}$에서는 지난 고정 밀도 결과의 계수 $\pi^2$가 사라지며, $d=(\log\kappa)^{-1}$에서는 보존된다. 두 경우 사이의 $d=\lambda/(\log\kappa)^2$에서는 속도 차가 정확히 $1/(\log\kappa)^2$ 차수이다. 이 구간의 계수와 초기 종양 분포가 시간에 따라 선택하는 전파 속도는 남아 있다. [앞선 고정 밀도 정리](https://github.com/dr-jun/open-math-agents/blob/0b78faeb8672c89d4995b25121a5f2511aa1adda/research/biomedical/tumor-invasion/v1.4.0/SharpLaw.lean)

## 증명

1. 원 파동에 적용하는 유한 구간 부등식 wave_bound에 세포 밀도 $a=e^{-2t}$, $b=e^{-t}$를 대입한다. $t\to\infty$이면 $\log(b/a)=t$, 유효 성장률은 $1-d$에 수렴한다. 따라서 모든 파동 속도 $c$에 대해 $c^2\ge4(1-d)$이다. 속도 2에서의 구성과 결합하면 $0\le2-c_*\le 2d/(1+\sqrt{1-d})$이다. $S\to0$의 결론과 $S\to\lambda$일 때의 상한 $\lambda$가 따른다.
2. 원래 진행파를 구성하는 이전 탄젠트 비교함수에서 위상 폭 $0<\alpha<\pi$, 기울기 인자 $0<m<2$를 고정한다. $q=4-(m\alpha/x)^2$라 두면 속도 $\sqrt q$의 진행파를 만들 때, 전선의 기질 밀도가 관여하는 조건은 $(m\alpha)^2[1+\tan^2(\alpha/2)]\le q S e^{-n}$이다. 여기서 $n$은 $m,\alpha$와 함께 고정하는 양수다. $S\to\infty$이면 조건이 충족된다. 이 속도에서는 $x^2(2-\sqrt q)\to (m\alpha)^2/4$이므로 $m\uparrow 2$, $\alpha\uparrow\pi$에서 $\liminf Y\ge\pi^2$이다. 상한은 $d\le D$에서 속도의 밀도 단조성과 고정 밀도 $D$의 정리로 얻는다.
3. $0<B<\lambda$를 고정하면 충분히 큰 $x$에서 $S\ge B$이다. $m=1/4$, $n=4$, 구간 매개변수 $P=1$, $u=1/4$, 위상 폭 $\alpha=\min(1,\sqrt{B e^{-4}})$를 사용한다. $\tan(\alpha/2)\le1$이어서 앞의 전선 조건을 만족하며, 나머지 비교식은 충분히 큰 $x$에서 모두 엄격하다. 이로부터 $\liminf Y\ge \alpha^2/64$를 얻고 $B\uparrow\lambda$로 보낸다. $d\to0$이므로 $d\le1/2$가 결국 성립하여 $\pi^2$ 상한도 적용된다.

## 검증과 공식 제출 범위

JointDensity.lean의 joint_abundant와 critical_positive, SparseLimit.lean의 joint_sparse, CriticalLimit.lean의 critical_upper가 세 조건을 다룬다. verify.sh는 공식 명제 파일과 MattGaiser의 파동 구성 파일을 해시로 대조하고, 의존 모듈부터 재컴파일한 뒤 새 정리 8개의 공리를 검사한다. 등록 명제 파일에는 미증명 선언이 포함되어 있다. 새 정리의 공리는 propext, Classical.choice, Quot.sound 세 가지다. 원 논문의 단조성을 증명하는 기존 공식 PR #187396은 별도로 심사 중이다. [공식 변경 파일](https://github.com/lefttosolve2/open-math-agents/pull/187396/files)

check_density.py는 $x=300,1000,10000$에서 세 가지 밀도 경로를 구간산술로 검사한다. 예컨대 $x=300,d=1/x^2$이면 정규화한 최소속도 차는 0.0002861보다 크고 1.000003보다 작다. 이 수치는 엄밀한 경계이며 실제 속도의 점 추정값은 별도로 구해야 한다.

    sh verify.sh /absolute/path/to/formal-conjectures /absolute/path/to/open-math-agents
