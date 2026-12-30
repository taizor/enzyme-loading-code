"""Figure 1: (a) enzyme-sharing graphs and their exact safe occupancies; (b) the three steady states of the example."""
import numpy as np, matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
plt.rcParams.update({'font.family':'sans-serif','font.sans-serif':['DejaVu Sans'],'font.size':9,'axes.labelsize':9,'xtick.labelsize':8,'ytick.labelsize':8,'pdf.fonttype':42,'axes.spines.top':False,'axes.spines.right':False})
K='#1f5aa6'; P='#ffffff'; ink='#222222'
fig=plt.figure(figsize=(6.3,4.1)); gs=fig.add_gridspec(2,1,height_ratios=[1.05,1],hspace=.16,left=.09,right=.985,top=.95,bottom=.105)
ax=fig.add_subplot(gs[0]); ax.set_xlim(0,15.75); ax.set_ylim(-1.55,2.55); ax.set_aspect('equal'); ax.axis('off')
def graph(x0,V,Ed,txt,title):
    for (a,b,n,bend) in Ed:
        p,q=np.array(V[a][:2]),np.array(V[b][:2]); m=(p+q)/2; d=q-p; nrm=np.array([-d[1],d[0]])/np.hypot(*d); c=m+bend*nrm
        t=np.linspace(0,1,40)[:,None]; B=(1-t)**2*p+2*t*(1-t)*c+t**2*q
        ax.plot(x0+B[:,0],B[:,1],color=ink,lw=1.3,zorder=1); mid=.25*p+.5*c+.25*q
        ax.text(x0+mid[0],mid[1],str(n),ha='center',va='center',fontsize=8,zorder=2,bbox=dict(boxstyle='square,pad=.12',fc='white',ec='none'))
    for (x,y,k) in V.values(): ax.scatter([x0+x],[y],s=80,c={'K':K,'P':P,'B':'#9a9a9a'}[k],edgecolors=ink,linewidths=1.2,zorder=3)
    xs=[v[0] for v in V.values()]; m=x0+(min(xs)+max(xs))/2
    ax.text(m,2.45,title,ha='center',va='center',fontsize=8); ax.text(m,-.95,txt,ha='center',va='center',fontsize=9)
graph(.35,{0:(0,1.6,'K'),1:(1.2,1.6,'P'),2:(0,0,'K'),3:(1.2,0,'P'),4:(2.2,.8,'K')},[(0,1,1,0),(2,1,1,0),(2,3,1,0),(4,3,1,0)],r'$\varphi^*=1$','no circuit')
graph(3.75,{0:(0,.8,'K'),1:(1.7,.8,'P')},[(0,1,1,.9),(0,1,1,-.9)],r'$\varphi^*=1/2$','pair')
sq={0:(0,1.6,'K'),1:(1.6,1.6,'P'),2:(1.6,0,'K'),3:(0,0,'P')}
graph(6.65,sq,[(0,1,1,0),(1,2,1,0),(2,3,1,0),(3,0,1,0)],r'$\varphi^*=1/2$','circuit of four')
graph(9.95,sq,[(0,1,2,0),(1,2,1,0),(2,3,1,0),(3,0,1,0)],r'$\varphi^*\approx0.39$','one dual site')
graph(13.2,{0:(0,0,'B'),1:(1.8,0,'B'),2:(.9,1.55,'B')},[(0,1,1,0),(1,2,1,0),(2,0,1,0)],r'$\varphi^*\approx0.54$','odd circuit')
ax.text(-.035,1.0,'a',transform=ax.transAxes,fontsize=11,fontweight='bold')
b=fig.add_subplot(gs[1])
lo,hi,mid=[l/(1+l) for l in(.17386,9.0656,1.2052)]   # loadings -> bound fractions
names=['kinase 1','phosphatase 1','kinase 2','phosphatase 2']; x=np.arange(4)
b.axhspan(0,.5,color='#e9eef5',lw=0,zorder=0); b.axhline(.5,color='#6b6b6b',lw=1,zorder=1)
b.plot(x,[hi,lo,hi,lo],'-o',color=K,ms=6,lw=1.2,label='stable'); b.plot(x,[lo,hi,lo,hi],'--s',color='#b3541e',ms=6,lw=1.2,label='stable, roles exchanged')
b.plot(x,[mid]*4,':D',color=ink,mfc='white',ms=6,lw=1.2,label='saddle')
b.set_ylim(0,1); b.set_yticks([0,.25,.5,.75,1],['0','0.25','0.5','0.75','1'])
b.set_xticks(x,names); b.set_xlim(-.25,4.75); b.set_ylabel('bound fraction')
b.legend(frameon=False,loc='upper right',fontsize=8,bbox_to_anchor=(1.01,1.04),handlelength=2.6)
b.text(4.7,.13,'all enzymes here:\nstable sign',ha='right',va='center',fontsize=8)
b.text(-.095,1.0,'b',transform=b.transAxes,fontsize=11,fontweight='bold')
fig.savefig('fig1.pdf')
