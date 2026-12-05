# 지방산 방출 말기에 남는 두 지질의 농도

Eliaš 등의 세포 내 지방분해 모형에서 아실기 전이(transacylation)가 빠를 때, 중성지방(triacylglycerol, TG)만 있던 초기 상태에서 출발해 말기의 TG와 디아실글리세롤(diacylglycerol, DG)을 각각 예측한다. 고정된 양수 $K,L,V,M$에 대해 무차원 전이율 $\kappa\to\infty$를 취한다. $T$는 방출 가능한 지방산의 $M/\kappa$가 남은 유일한 시각이다. 원문 식 (2.2)–(2.4)의 초기조건 $s(0)=1$, $q(0)=f(0)=0$을 사용한다. [원문 §2](https://arxiv.org/html/2209.06667v1#S2) · [원문 §5.3](https://arxiv.org/html/2209.06667v1#S5.SS3)

다음 두 식의 계수는 $K,L,V,M$만으로 정해진다. 중간 시점의 농도 측정이 필요하지 않다.

$$q(T)=w(M)/\kappa+O_M(\kappa^{-2}),\qquad
s(T)=[M-w(M)/(2L)]/\kappa+O_M(\kappa^{-2}).$$

두 선도계수는 모두 양수다. 시각 자체도 $T=2K\log\kappa+C_M+O_M(\kappa^{-1/3})$이다. 아래에 $w$와 $C_M$의 계산식을 제시한다. $2LKV=1$이면 $C_M=2-2K\log M$이다. 모든 시간·농도는 무차원이고, $O_M$의 상수는 고정한 $K,L,V,M$에 의존한다. 이 결과는 원문의 말기 근사를 보완한다. 지질 분해 반응의 생체 내 조절 역할은 이 모형만으로 판정할 수 없다.

## DG 농도를 남은 지방산의 함수로 쓰기

$\delta=1/\kappa$, $x=\kappa s$, $y=\kappa q$, $z=x+y/(2L)=\kappa(1-f/2)$라 쓴다. $A=x/(K+\delta x)$, $B=Vy/(1+\delta y)$, $U=Vy^2$이면 시간 미분은 $\dot x=-A+U$, $\dot y=L(A-B-2U)$, $\dot z=-(A+B)/2$이다. 비음수 해에서 $z$는 $\kappa$에서 0으로 엄격히 감소한다. 따라서

$$y'_\kappa(z)=F_\delta(z,y_\kappa),\qquad
F_\delta=-2L+4L(B+U)/(A+B),\qquad y_\kappa(\kappa)=0.$$

물리적 삼각형 $0\le y\le 2Lz$가 보존된다. 또한 $Vy^2\le A\le x/K$이다. 처음에는 엄격하고, 등호에서 $\dot x=0$, $\dot y=-LV[y/(1+\delta y)+y^2]<0$이므로 경계를 바깥쪽으로 통과할 수 없다. 양수인 $z$에서 등호점은 $y>0$이다. 포화항을 선형화한 $\delta=0$에도 같은 논증이 적용된다. $A+B\ge m z$이며 $m=\min\{1/(K+1),2LV/(1+2L)\}>0$이다. 이는 $z\le\kappa$와 $y\le2Lz$에서 따른다. $A+B\le\max(1/K,2LV)z$도 성립하므로 양의 유한한 시간에 $z=0$이 되지 않는다. [앞선 시간 추정과 원래 초기조건](https://github.com/dr-jun/open-math-agents/blob/328212c4fef5566e5dbd79434b1300dfc7115539/research/biomedical/lipolysis/v1.5.0/README.md)

## 극한 함수의 구성과 유일성

$b=KV-1/(2L)$, $d=4LKV$, $c=\min(1,2LKV)$, $C=\max(1,2LKV)$로 두면
$$F_0(z,y)=-2L+d(y+y^2)/(z+b y),\qquad cz\le z+b y\le Cz.$$
$R>M$에서 $w_R(R)=0$으로 놓고 $w_R'=F_0(z,w_R)$를 작은 $z$ 방향으로 적분한다. 이는 $x(0)=R,y(0)=0$으로 시작한 비포화 시간계의 궤적이다. 삼각형의 불변성과 위의 도함수 상하계로 모든 $0<z\le R$에서 정의되며 $0\le w_R\le\min(2Lz,\sqrt{z/(KV)})$이다. $S>R$이면 $w_S(R)\ge0$이고 유일성에 의해 $w_S\ge w_R$이다. 모든 양의 콤팩트 구간에서 분모가 0에서 떨어지고 도함수가 균일 유계다. 따라서 단조 점별극한 $w$가 그 구간에서 균일극한이며, 적분 방정식에 대입하면 $w'=F_0(z,w)$이다. $R>z$이면 축에서 시간 미분 $\dot y=Lx/K>0$이므로 $w_R(z)>0$이다. $Vw^2\le (z-w/(2L))/K$까지 극한에 전달되므로 $0<w(z)<2Lz$이다.

두 농도 $y,w$에서 $F_0(z,y)-F_0(z,w)=a(z,y,w)(y-w)$이다. 삼각형 전체에서
$$a=\frac{d[z(1+y+w)+b y w]}{(z+b y)(z+b w)}
\ \ge\ \frac{d(1+w)}{C^2 z}>0.$$
분자의 나머지 항은 $y(z+bw)\ge0$이다. $d(1+B_*)\ge3C^2$인 $B_*>0$를 정한다. $Z$를 충분히 크게 택하면 $z\ge Z,\ 0\le y\le B_*$에서 $d(y+y^2)/(cz)\le L$이고 따라서 $F_0\le-L$이다. $R$에서 0으로 시작한 해는 작은 $z$ 방향으로 거리 $B_*/L$ 이내에 $B_*$에 도달하고, $z\ge Z$에서 다시 그 아래로 떨어지지 않는다. 이 주장은 $R\ge Z+B_*/L$에 적용된다. $R\to\infty$이면 $w(z)\ge B_*$이고 $a(z,y,w(z))\ge3/z$이다. 다른 전역 삼각형 해와의 차이는 $e'=ae$이고 $|e(R)|\le2LR$이다. $Z\le z<R$에서 $|e(z)|\le 2LR(z/R)^3$이므로 극한 함수가 유일하다.

## 개별 농도의 오차

$m_0=\min(1/K,2LV)$, $P=K^{-2}+4VL^2$, $J=2LV+1/K$라 쓴다. $D=A+B$, $N=B+U$로 두고, 아래 첨자 0은 같은 $z,y$에서 $\delta=0$으로 평가했다는 뜻이다. $D\ge mz$, $D_0\ge m_0z$, $|D-D_0|\le P\delta z^2$, $|N-N_0|\le4VL^2\delta z^2$, $N_0\le Jz$가 위 불변 영역에서 성립한다. 두 분수의 차를 전개하면
$$|F_\delta-F_0|\le Q\delta z,\qquad
Q=4L[4VL^2/m+JP/(m m_0)].$$
$e=y_\kappa-w$는 $e'=ae+r$, $|r|\le Q\delta z$를 만족한다. $H>\max(Q,2L)$를 고르면 $|e(\kappa)|\le H\delta\kappa^2$이다. $Z\le z\le\kappa$에서 작은 $z$ 방향의 상하 비교함수 $\pm H\delta z^2$를 사용한다. 위쪽 경계에서 그 방향의 오차 미분은 $-aH\delta z^2-r\le-(3H-Q)\delta z<-2H\delta z$이고, 아래쪽 경계도 $-e$에 같은 계산을 적용한다. 따라서 $|e(z)|\le H\delta z^2$이다. $M<Z$에서는 $a\ge0$을 사용해 역방향 적분하면 $|e(M)|\le\delta[HZ^2+Q(Z^2-M^2)/2]$이다. $q=\delta y$, $s=\delta(z-y/(2L))$로 환산하면 맨 위의 두 오차식이 나온다.

## 방출 시각의 유한 보정값

$D_\infty(z)=(z-w(z)/(2L))/K+Vw(z)$로 두면
$$C_M=2-2K\log M+\int_M^\infty\left[2/D_\infty(z)-2K/z\right]dz.$$
정확한 시각은 $T=\int_M^\kappa 2/D(z,y_\kappa(z))\,dz$이다. 기준 함수 $A_{\rm ref}=z/(K+\delta z)$에 대해 $|D-A_{\rm ref}|\le[1/(2LK)+V]y\le C_1\sqrt z$이다. $A_{\rm ref}\ge z/(K+1)$, $D\ge mz$이므로 $|2/D-2K/z-2\delta|\le C_2 z^{-3/2}$이다. 같은 부등식이 $\delta=0,w$에서도 성립해 매개변수에 무관한 적분 가능 꼬리가 생긴다.

농도 오차에서 모든 $M\le z\le\kappa$에 대해 $|y_\kappa(z)-w(z)|\le C_M'\delta z^2$를 얻는다. 따라서 $|D(z,y_\kappa)-D_\infty(z)|\le C_M''\delta z^2$이고 $|2/D-2/D_\infty|\le C_M'''\delta$이다. 보정 적분을 $U=\kappa^{2/3}$에서 나눈다. $[M,U]$의 차는 $O_M(\delta U)$, 양쪽의 꼬리는 $O(U^{-1/2})$이다. 기준항의 적분은 $2K\log(\kappa/M)+2-2M/\kappa$이므로 표시한 $O_M(\kappa^{-1/3})$ 오차가 따른다. $2LKV=1$이면 $D_\infty=z/K$라서 적분은 정확히 0이다. 오차 지수의 최적성은 미확인이다.

## 재현과 검증 범위

$K=L=V=M=1$에서 계산한 $w(1)$은 0.485257776이고 TG의 계수는 0.757371112이다. $\kappa=8192$에서 원 방정식의 대응값 $\kappa q$와 $\kappa s$는 0.485232260과 0.757383870이었다. 수치 결과는 모형 안의 무차원 농도다. check_profile.py는 네 모수 조합, 네 전이율에 대해 원 시간계의 Radau 적분, 말기 함수의 DOP853 적분, 두 방출 시각 차의 독립적 구적을 대조한다.

위 본문은 극한 함수 구성부터 시각 오차까지의 수학적 증명이다. Lean은 원 동역학의 위상식 항등식, 할선 기울기와 하한, 포화 오차, 역방향 비교 부등식 및 물리 농도 환산을 검사한다. 극한 함수의 존재와 무한구간 적분의 극한은 본문에서 증명했다. 기존 dr-jun PR은 원문 보조정리 4.1의 단축 증명이며, 이번 보충 결과가 다루는 명제는 별개다. [공식 PR #194699의 변경 파일](https://github.com/lefttosolve2/open-math-agents/pull/194699/files) · [등록 문제](https://lefttosolve.com/p/arxiv-2209.06667)

    sh verify.sh /absolute/path/to/formal-conjectures /absolute/path/to/open-math-agents
